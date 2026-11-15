use std::{backtrace::Backtrace, collections::{HashMap, HashSet}, ptr::hash, sync::{Arc, Mutex, RwLock}};

use crate::{
    cli::{CompBackend, InputFlags, Target}, fcparse::fcparse::{self as fparse, AstRoot, Attr, BinaryOp, CmpOp, FuncArg, FuncTable, UnaryOp}, lexer::lexer::Intrinsic, mir::mir::{AtomicOp, AtomicOrdering, FBlock, FDataDef, FDataItem, FFunction, FFunctionKind, FInstr, FModule, FTerm, FTypeDef, FVal, FValue, IRBinOp, IRCmpOp, MIRTranslator}, seman::seman::{substitute_ftype, FSymbol, FType, OverloadTable, StructTable, SymbolTable, VarPosition}
}; // AstNode;
use fparse::AstNode;
use indexmap::IndexSet;

#[derive(Debug, Clone)]
pub enum ValDat {
    Symbol(FSymbTabData),
    ImmVal(Numerical), // immediate value
    None,
}

#[derive(Debug, Clone, Copy)]
pub enum Numerical {
    uint(u64),
    int(i64),
    float(f64),
    heapptr(u64),
    boolean(bool),
    None,
}

#[derive(Debug)]
pub struct CodeGen {
    ast: Arc<Vec<AstRoot>>,
    cur_ast: usize,
    pub sbuf: String,
    pub module: FModule,
    pub fbuild: FuncBuilder,
    pub symb_table: SymbolTable,
    func_tab: Arc<FuncTable>,
    struct_tab: Arc<StructTable>,
    trait_tab: Arc<fparse::TraitTable>,
    should_push: bool,
    tmp_ctr: usize,
    dslbl_ctr: usize,
    local_funcs: HashSet<String>,
    pub specialization_signatures: Vec<fparse::FuncDat>,
    pub specialization_errors: Vec<crate::logger::logger::LogMessage>,
    owned_generics: HashSet<String>,
    labels: HashMap<String, usize>, // usize for sbuf idx
    loop_exits: Vec<String>,
    loop_conts: Vec<String>,
    matched_overloads: OverloadTable, // call idx -> overload idx, ret type
    need_addr: bool,
    expected_type: FType,
    usedmods: Vec<String>,
    curmod: String,
    flags: Arc<InputFlags>,
    genfuncs: Arc<HashMap<String, AstRoot>>, // generic functions 
    genimpls: Arc<HashMap<String, AstRoot>>, // generic struct implementations
    deffered_gen: Vec<AstRoot>, // for generics mostly
    pub prev_gen: Arc<RwLock<IndexSet<String>>>, // which generic functions were already generated 
}

impl CodeGen {
    pub fn new(ast: Arc<Vec<AstRoot>>, mo: OverloadTable, 
        fnctb: Arc<FuncTable>, struct_tab: Arc<StructTable>, trait_tab: Arc<fparse::TraitTable>, flags: Arc<InputFlags>,
        genfuncs: Arc<HashMap<String, AstRoot>>,
        genimpls: Arc<HashMap<String, AstRoot>>,
        prev_gen: Arc<RwLock<IndexSet<String>>>)
        -> CodeGen {
        CodeGen {
            ast: ast,
            cur_ast: 0,
            sbuf: String::new(),
            module: FModule::new(),
            fbuild: FuncBuilder::new(),
            func_tab: fnctb,
            struct_tab: struct_tab,
            trait_tab,
            should_push: true,
            symb_table: SymbolTable::new(),
            tmp_ctr: 0,
            dslbl_ctr: 0,
            labels: HashMap::new(),
            loop_exits: Vec::new(),
            loop_conts: Vec::new(),
            matched_overloads: mo,
            local_funcs: HashSet::new(),
            specialization_signatures: Vec::new(),
            specialization_errors: Vec::new(),
            owned_generics: HashSet::new(),
            need_addr: false,
            expected_type: FType::none,
            usedmods: Vec::new(),
            curmod: "main".into(),
            flags: flags,
            genfuncs,
            genimpls,
            deffered_gen: Vec::new(),
            prev_gen: prev_gen,
        }
    }

    fn get_use_paths(&mut self) -> Vec<String> {
        let mut res = Vec::new();
        res.push(self.curmod.clone());
        res.extend(self.usedmods.iter().cloned());
        res
    }

    pub fn gen_everything(&mut self, nomain: bool) {
        self.gen_struct_typedefs();
        self.queue_generic_impls();
        let mut had_main = false;
       
        while let Some(r) = self.ast.get(self.cur_ast) {
            if !self.should_gen(&r) {
                self.cur_ast += 1;
                continue;
            }

            let node_cl = r.node.clone();
            let mut was_func = false;
            if let AstNode::Function { name, ret_type, args, .. } = &node_cl {
                was_func = true;
                if (name.path_to_string() == "main::main") && (!had_main) && 
                    (!nomain) {
                    had_main = true;
                    self.gen_prologue(&args, ret_type.clone());
                }
            };
            
            let _gdat = self.gen_expr(node_cl);
            self.cur_ast += 1;

            while !self.deffered_gen.is_empty() {
                let ars: Vec<AstRoot> = self.deffered_gen.drain(..).collect(); 
                for ar in ars {
                    let name = ar.node.get_func_name();

                    let claimed = self.owned_generics.remove(&name) || {
                        self.prev_gen.write().unwrap().insert(name.clone())
                    };
                    if !claimed { continue; }
                    if let Some(signature) = fparse::FuncDat::new_from_astn(&ar.node) {
                        self.specialization_signatures.push(signature);
                    }
                    let saved_overloads = self.matched_overloads.clone();
                    self.analyze_specialization(&ar);
                    if self.specialization_errors.is_empty() { self.gen_expr(ar.node); }
                    self.matched_overloads = saved_overloads;

                }
            }
        }
        for signature in self.specialization_signatures.clone() {
            let symbol = signature.symbol_name(0);
            if self.local_funcs.contains(&symbol) || self.module.funcs.iter().any(|f| f.name == symbol) { continue; }
            let (types, ret, variadic) = FType::abi_signature(&signature.args.iter().map(|a| a.ftype.clone()).collect::<Vec<_>>(), &signature.ret_type);
            let mut function = FFunction::new(symbol, false, types.iter().enumerate().map(|(i,t)|
                (FValue::new(FVal::VarTmp(format!("arg_{i}")), t.clone()), t.clone())).collect(), ret, FFunctionKind::Extern);
            function.variadic = variadic;
            self.module.add_func(function);
        }
        self.finalize(); 
    }

    fn gen_struct_typedefs(&mut self) {
        let defs: Vec<(String, usize, Vec<(FType, usize)>)> = self.struct_tab.tab
            .iter()
            .filter(|(_, info)| info.generic_params.is_empty())
            .map(|(name, info)| {
                let items = if info.is_union() || info.is_enum() {
                    let mut payload = info.size.saturating_sub(if info.is_enum() { 8 } else { 0 });
                    if info.is_enum() {
                        vec![(FType::uint, 1), (FType::ubyte, payload)]
                    } else {
                        vec![(FType::ubyte, info.size)]
                    }
                } else { info.fields.iter()
                    .map(|field| match &field.1.ftype {
                        FType::Array(el, 0) => (FType::Ptr, 1),
                        FType::Array(el, count) => ((*el.clone()), *count),
                        other => (other.clone(), 1),
                    })
                    .collect() };
                (name.clone(), info.max_alignment, items)
            })
            .collect();

        let mut defs = defs;
        defs.sort_by_key(|(name, _, _)| name.len());
        for (name, align, items) in defs {
            let qname = name.replace("::", "_");
            if self.module.typedefs.iter().any(|td| td.name == qname) {
                continue;
            }
            self.module.add_typedef(FTypeDef {
                name: qname,
                align: Some(align as u64),
                items,
            });
        }
    }

    fn queue_generic_impls(&mut self) {
        let mut queued = Vec::new();
        for (template_name, impl_ast) in self.genimpls.iter() {
            let template = match self.struct_tab.tab.get(template_name) {
                Some(info) => info,
                None => continue,
            };
            let mut params: Vec<String> = template.generic_params.iter()
                .map(|g| g.name.clone())
                .collect();
            let body = match &impl_ast.node {
                AstNode::StructImpl { body, .. } => &body.node,
                _ => continue,
            };
            let methods = match body {
                AstNode::CodeBlock { exprs } => exprs,
                _ => continue,
            };
            for (concrete_name, info) in &self.struct_tab.tab {
                if info.generic_origin.as_deref() != Some(template_name.as_str()) {
                    continue;
                }
                let substitutions: HashMap<String, FType> = params.iter()
                    .cloned()
                    .zip(info.generic_args.iter().cloned())
                    .collect();
                for method in methods {
                    if let Some(specialized) = specialize_method(
                        &method.node, template_name, concrete_name, &substitutions
                    ) {
                        queued.push(AstRoot::new(specialized, method.line));
                    }
                }
            }
        }
        self.deffered_gen.extend(queued);
    }

    pub fn translate<T: MIRTranslator>(&self, backend: &mut T) 
    -> T::Output {
        backend.translate_module(&self.module)
    } 

    pub fn write_file(&self, fname: &str) -> Result<(), std::io::Error> {
        if let Some(parent) = std::path::Path::new(fname).parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(fname, &format!("{}", self.module))?;

        Ok(())
    }

    /// Generates prologue (main func)
    /// Check ret type first!
    fn gen_prologue(&mut self, args: &Vec<FuncArg>, ret_type: FType) {
        let main_args: Vec<(FValue, FType)> = args.iter()
            .map(|fa| (
                FValue::new(FVal::VarTmp(fa.name.clone()), fa.ftype.clone()),
                fa.ftype.clone()
            ))
            .collect();

        let f_ret_ty = match &ret_type {
            FType::none => FType::int,
            other => other.clone(),
        };

        let mut mainf = FFunction::new(
            "main".into(),
            true,
            main_args.clone(),
            f_ret_ty,
            FFunctionKind::Local,
        );

        let start_blk = FBlock::new("start".into());
        mainf.add_blk(start_blk);
        if ret_type != FType::none {
            let tmp = self.new_temp(&ret_type);
            mainf.assign_instr(
                tmp.clone(),
                ret_type,
                FInstr::Call("main_main_0".into(), main_args)
            );
            mainf.add_term(FTerm::Return(Some(tmp)));
        } else {
            mainf.add_instr(
                FInstr::Call("main_main_0".into(), main_args)
            );
            mainf.add_term(FTerm::Return(Some(
                FValue::new(
                    FVal::IConst(0),
                    FType::int
                )
            )));
        }

        self.local_funcs.insert(mainf.name.clone());
        self.module.add_func(mainf);
    }

    fn finalize(&mut self) {
        // for llvm: pre-declare imported/externed functions 
        match self.flags.backend.as_ref().unwrap() {
            CompBackend::LLVM => {
                for (fname, fdat) in self.func_tab.ft.iter() {
                    if self.local_funcs.contains(fname) {
                        continue;
                    }
                    for (idx, o) in fdat.iter().enumerate() {
                        if o.name.get_generics().len() > 0
                            || o.args.iter().any(|arg| contains_generic_ftype(&arg.ftype))
                            || contains_generic_ftype(&o.ret_type) {
                            continue;
                        }
                        let mut abi_args = Self::abi_args(&o.args);
                        if matches!(o.ret_type, FType::Struct(_)) {
                            abi_args.insert(0, FuncArg::new("__hidden_sret".into(), FType::Ptr));
                        }
                        let params = abi_args.iter().map(|a| a.into_fmir()).collect();
                        
                        let name = match o.real_name.as_ref() {
                            Some(v) => v.replace("::", "_"),
                            None => 
                                format!("{}_{}", fname.replace("::", "_"), idx)
                        };

                        let ff = FFunction { 
                            name,
                            public:  false,
                            params, 
                            ret_ft: if matches!(o.ret_type, FType::Struct(_)) { FType::Ptr } else { o.ret_type.clone() },
                            blocks:  Vec::new(),
                            kind:    FFunctionKind::Extern,
                            cur_blk: 0,
                            variadic: matches!(o.args.last().map(|a| &a.ftype), Some(FType::Variadic(el)) if matches!(**el, FType::none)),
                        };

                        self.module.add_func(ff);
                    }
                }
            }
            other => {}
        }
    }

    fn gen_expr(&mut self, node: AstNode) -> GenData {
        let mut res = GenData::new();
        match node {
            AstNode::Function { name, args, ret_type, body, public } => {
                let generics = name.get_generics();
                if !generics.is_empty() {
                    return res;
                }

                self.gen_func(&name, args, ret_type, body, 0, public); 
            }
            AstNode::FunctionOverload { func, idx, public } => {
                let (name, args, ret_type, body) = match *func {
                    AstNode::Function { name, args, ret_type, body, public: _ } => {
                        (name, args, ret_type, body)
                    }
                    _other => unreachable!()
                };

                let generics = name.get_generics();
                if !generics.is_empty() {
                    return res;
                }

                self.gen_func(&name, args, ret_type, body, idx, public); 
            }
            AstNode::ReturnVal { val } => {
                let rightd = self.gen_expr(val.node);
                let ret_val = if matches!(rightd.ftype, FType::Struct(_)) {
                    // if stack struct being returned, do sret
                    let snm = rightd.ftype.if_struct().unwrap();
                    let (tot_size, max_al) = self.get_struct_size(&snm);

                    let to_ptr = self.fbuild.args_passed.get(0)
                        .unwrap()
                        .name
                        .clone()
                        ;
                    let to_val = FValue::new(FVal::VarTmp(to_ptr), FType::Ptr);

                    let args = vec![
                        (to_val.clone(), FType::Ptr), //dst 
                        (rightd.val.clone().unwrap(), FType::Ptr), // src 
                        (FValue::new(FVal::UConst(tot_size as u64), FType::uint),
                         FType::uint)
                    ];
                    
                    self.fbuild.add_instr(FInstr::Call(
                        "memcpy".into(),
                        args,
                    ));
                    
                    Some(to_val)
                } else {
                    rightd.val.clone()
                };

                res.returned = true;

                let dropped = self.symb_table.to_drop();
                let mut except = Vec::new();
                if let Some(ref v) = rightd.val {
                    except.push(v.clone());
                };

                self.leave_scope_clean(&dropped, except);

                self.fbuild.add_term(FTerm::Return(ret_val));
            }
            AstNode::CallValue { callee, args } => {
                let old_addr = std::mem::replace(&mut self.need_addr, false);
                let target = self.gen_expr(*callee);
                self.need_addr = old_addr;
                let FType::Function(params, ret) = &target.ftype else { unreachable!("checked function pointer") };
                let captured = self.new_temp(&target.ftype);
                self.fbuild.assign_instr(captured.clone(), target.ftype.clone(), FInstr::Copy(target.ftype.clone(), target.val.unwrap()));
                let (fargs, _, boundary) = self.lower_call_args(&args, params, ret);
                res.ftype = *ret.clone();
                let instr = FInstr::Invoke(captured, fargs, boundary);
                if res.ftype == FType::none { self.fbuild.add_instr(instr); }
                else {
                    let tmp = self.new_temp(&res.ftype);
                    self.fbuild.assign_instr(tmp.clone(), res.ftype.clone(), instr);
                    res.val = Some(tmp);
                }
            }
            AstNode::Call { func_name, args, idx } => {
                let requested_name = func_name.path_to_string();
                let local = requested_name.strip_prefix(&format!("{}::", self.curmod)).unwrap_or(&requested_name);
                if self.symb_table.get(local).is_some() {
                    return self.gen_expr(AstNode::CallValue { callee: Box::new(AstNode::Variable(local.into())), args });
                }
                if let Some((enum_name, variant)) = requested_name.rsplit_once("::") {
                    let paths = self.get_use_paths();
                    if let Some(info) = self.struct_tab.get(enum_name, &paths) {
                        if info.is_enum() {
                            if let Some(field) = info.fields.get(variant) {
                                let align = match info.max_alignment { ..5 => 4, 5..9 => 8, _ => 16 };
                                let ptr = self.new_temp(&FType::Ptr);
                                self.fbuild.assign_instr(ptr.clone(), FType::Ptr,
                                    FInstr::Alloca(align, info.size as u64));
                                let disc = info.fields.keys().position(|v| v == variant).unwrap_or(0);
                                self.fbuild.add_instr(FInstr::Store(
                                    ptr.clone(), FValue::new(FVal::UConst(disc as u64), FType::uint), FType::uint));
                                if !matches!(field.ftype, FType::none) {
                                    let payload = self.gen_expr(args[0].node.clone());
                                    let addr = self.new_temp(&FType::Ptr);
                                    self.fbuild.assign_instr(addr.clone(), FType::Ptr,
                                        FInstr::BinaryOp(IRBinOp::Add, ptr.clone(), FValue::new(FVal::UConst(field.offset as u64), FType::Usize)));
                                    self.fbuild.add_instr(FInstr::Store(addr, payload.val.unwrap(), payload.ftype));
                                }
                                res.val = Some(ptr);
                                res.ftype = FType::Struct(info.name.clone());
                                return res;
                            }
                        }
                    }
                }
                let (ov_idx, ret_type) = match self
                        .matched_overloads.get(&idx) {
                    Some(f) => {
                        f.clone()
                    }   
                    None => {
                        panic!("Can't get ret type for func call")
                    }
                };

                let paths = self.get_use_paths();
                let requested_name = func_name.path_to_string();
                let lookup_name = if self.func_tab.get_func(&requested_name, &paths).is_some() {
                    requested_name.clone()
                } else {
                    let (owner, method) = requested_name.rsplit_once("::")
                        .unwrap_or((requested_name.as_str(), ""));
                    format!("{}::{}", self.struct_tab.template_name(owner), method)
                };
                let mut func_dat = self.func_tab
                    .get_func(&lookup_name, &paths)
                    .unwrap()
                    .get(ov_idx.unwrap())
                    .unwrap()
                    .clone();

                let params = func_dat.args.iter().map(|a| a.ftype.clone()).collect::<Vec<_>>();
                let (fargs, args_ft, boundary) = self.lower_call_args(&args, &params, &ret_type);

                let generics = func_dat.name.get_generics();
                let canonical_name = func_dat.name.path_to_string();
                let is_atomic = canonical_name.starts_with("std::core::atomic::");
                let generated_fname = match generics.is_empty() || is_atomic {
                    false => {
                        let res = self.gen_generic_func(
                            &func_dat.name.path_to_string(),
                            args_ft,
                            &ret_type
                        );
                        Some(res)
                    }
                    true => None,
                }; 
                

                let mut has_rn = false;
                let mname: String = match self.func_tab
                        .get_func(&lookup_name, &paths) {
                    Some(v) => {
                        let fin_idx = match ov_idx {
                            Some(v) => v,
                            None => 0
                        };

                        let f = v.get(fin_idx);
                        let unf = f.unwrap();
                        has_rn = unf.real_name.is_some();
                        if requested_name != lookup_name && !has_rn {
                            requested_name.replace("::", "_")
                        } else {
                            unf.real_name.clone().unwrap_or(
                                unf.name.path_to_segs().join("_")
                            )
                    }  
                    }
                    None => {
                        func_name.path_to_segs().join("_")
                    }
                };

                let name = match (ov_idx, generated_fname.is_some()) {
                    (_, true) => generated_fname.unwrap(),
                    (Some(v), false) if !has_rn => format!("{}_{}", mname, v),
                    _other => format!("{}", mname)
                };

                let atomic_ordering = |value: &FValue| match value.val {
                    FVal::UConst(0) => Some(AtomicOrdering::Relaxed),
                    FVal::UConst(1) => Some(AtomicOrdering::Acquire),
                    FVal::UConst(2) => Some(AtomicOrdering::Release),
                    FVal::UConst(3) => Some(AtomicOrdering::AcqRel),
                    FVal::UConst(4) => Some(AtomicOrdering::SeqCst),
                    _ => None,
                };
                let atomic_kind = canonical_name.strip_prefix("std::core::atomic::");
                let builtin_atomic = match (atomic_kind, fargs.as_slice()) {
                    (Some("load_ptr"), [(address, _), (order, _)]) => atomic_ordering(order)
                        .map(|ordering| FInstr::AtomicLoad(ordering, address.clone(), ret_type.clone())),
                    (Some("store_ptr"), [(address, _), (value, value_ft), (order, _)]) => atomic_ordering(order)
                        .map(|ordering| FInstr::AtomicStore(ordering, address.clone(), value.clone(), value_ft.clone())),
                    (Some("exchange_ptr"), [(address, _), (value, value_ft), (order, _)]) => atomic_ordering(order)
                        .map(|ordering| FInstr::AtomicRmw(AtomicOp::Exchange, ordering, address.clone(), value.clone(), value_ft.clone())),
                    (Some(kind), [(address, _), (value, value_ft), (order, _)]) => {
                        let op = if kind.starts_with("add_") { Some(AtomicOp::Add) }
                            else if kind.starts_with("sub_") { Some(AtomicOp::Sub) }
                            else if kind.starts_with("exchange_") { Some(AtomicOp::Exchange) }
                            else { None };
                        op.zip(atomic_ordering(order)).map(|(op, ordering)|
                            FInstr::AtomicRmw(op, ordering, address.clone(), value.clone(), value_ft.clone()))
                    }
                    _ => None,
                };
                let instr = if let Some(atomic) = builtin_atomic {
                    atomic
                } else if boundary.is_some() {
                    FInstr::Invoke(FValue::new(FVal::VarGlb(name), func_dat.function_type()), fargs, boundary)
                } else { FInstr::Call(name, fargs) };
                let tmpvar = self.new_temp(&ret_type);

                res.val = Some(tmpvar.clone());
                res.ftype = ret_type.clone();
                
                if ret_type != FType::none {
                    self.fbuild.assign_instr(
                        tmpvar, 
                        ret_type, 
                        instr
                    );
                } else {
                    self.fbuild.add_instr(instr);
                }
            }
            AstNode::Match { value, arms } => {
                let value_data = self.gen_expr(value.node);
                let end = self.alloc_label();
                let mut next = self.alloc_label();
                let mut result_tmp: Option<FValue> = None;
                let missing = self.alloc_label();
                let mut all_returned = true;
                for (idx, (pattern, body)) in arms.iter().enumerate() {
                    let body_label = self.alloc_label();
                    let is_last = idx + 1 == arms.len();
                    let next_label = if is_last { missing.clone() } else { next.clone() };
                    let cond = match pattern {
                        fparse::MatchPattern::Wildcard => {
                            self.fbuild.add_term(FTerm::Jump(body_label.clone()));
                            None
                        }
                        fparse::MatchPattern::Int(v) => Some(self.gen_cmp_op(
                            CmpOp::Eq, value_data.clone(), GenData {
                                var: None, ftype: value_data.ftype.clone(),
                                val: Some(FValue::new(FVal::IConst(*v), value_data.ftype.clone())),
                                qtype: None, instrs: Vec::new(), returned: false, by_addr: false,
                            })),
                        fparse::MatchPattern::Uint(v) => Some(self.gen_cmp_op(
                            CmpOp::Eq, value_data.clone(), GenData {
                                var: None, ftype: value_data.ftype.clone(),
                                val: Some(FValue::new(FVal::UConst(*v), value_data.ftype.clone())),
                                qtype: None, instrs: Vec::new(), returned: false, by_addr: false,
                            })),
                        fparse::MatchPattern::Bool(v) => Some(self.gen_cmp_op(
                            CmpOp::Eq, value_data.clone(), GenData {
                                var: None, ftype: FType::bool,
                                val: Some(FValue::new(FVal::UConst(*v as u64), FType::bool)),
                                qtype: None, instrs: Vec::new(), returned: false, by_addr: false,
                            })),
                        fparse::MatchPattern::Path(path) | fparse::MatchPattern::PathBinding(path, _) => {
                            let segs = path.path_to_segs();
                            let owner = segs[..segs.len().saturating_sub(1)].join("::");
                            let variant = segs.last().cloned().unwrap_or_default();
                            let paths = self.get_use_paths();
                            let info = self.struct_tab.get(&owner, &paths)
                                .expect("unknown enum in match pattern");
                            let disc = info.fields.keys().position(|v| v == &variant).unwrap_or(usize::MAX);
                            let disc_tmp = self.new_temp(&FType::uint);
                            self.fbuild.assign_instr(disc_tmp.clone(), FType::uint,
                                FInstr::Load(value_data.val.clone().unwrap(), FType::uint));
                            Some(self.gen_cmp_op(CmpOp::Eq,
                                GenData { var: None, ftype: FType::uint, val: Some(disc_tmp), qtype: None, instrs: Vec::new(), returned: false, by_addr: false },
                                GenData { var: None, ftype: FType::uint, val: Some(FValue::new(FVal::UConst(disc as u64), FType::uint)), qtype: None, instrs: Vec::new(), returned: false, by_addr: false }))
                        }
                    };
                    if let Some(cond) = cond {
                        self.fbuild.add_term(FTerm::Branch { cond, then_bl: body_label.clone(), else_bl: next_label.clone() });
                    }
                    self.fbuild.add_block(body_label);
                    let binding_name = match pattern {
                        fparse::MatchPattern::PathBinding(path, name) => Some((path, name)),
                        _ => None,
                    };
                    let has_binding = binding_name.is_some();
                    if let Some((path, name)) = binding_name.as_ref() {
                        let segs = path.path_to_segs();
                        let owner = segs[..segs.len().saturating_sub(1)].join("::");
                        let variant = segs.last().cloned().unwrap_or_default();
                        let paths = self.get_use_paths();
                        if let Some(info) = self.struct_tab.get(&owner, &paths) {
                            if let Some(field) = info.fields.get(&variant) {
                                if !matches!(field.ftype, FType::none) {
                                    let tmp = self.new_temp(&field.ftype);
                                    let addr = self.new_temp(&FType::Ptr);
                                    self.fbuild.assign_instr(addr.clone(), FType::Ptr,
                                        FInstr::BinaryOp(IRBinOp::Add, value_data.val.clone().unwrap(), FValue::new(FVal::UConst(field.offset as u64), FType::Usize)));
                                    self.fbuild.assign_instr(tmp.clone(), field.ftype.clone(), FInstr::Load(addr, field.ftype.clone()));
                                    self.symb_table.enter_scope();
                                    self.symb_table.newsymb(FSymbol::new(name.to_string(), VarPosition::None, field.ftype.clone()));
                                    self.fbuild.assign_instr(FValue::new(FVal::VarTmp(name.to_string()), field.ftype.clone()), field.ftype.clone(), FInstr::Copy(field.ftype.clone(), tmp));
                                }
                            }
                        }
                    }
                    let body_data = self.gen_expr(body.node.clone());
                    if let Some(body_val) = body_data.val.clone().filter(|_| !body_data.returned) {
                        if result_tmp.is_none() {
                            result_tmp = Some(self.new_temp(&body_data.ftype));
                            res.ftype = body_data.ftype.clone();
                        }
                        self.fbuild.assign_instr(result_tmp.clone().unwrap(), body_data.ftype.clone(),
                            FInstr::Copy(body_data.ftype.clone(), body_val));
                    }
                    all_returned &= body_data.returned;
                    if !body_data.returned { self.fbuild.add_term(FTerm::Jump(end.clone())); }
                    if has_binding { self.symb_table.exit_scope(); }
                    if !is_last { self.fbuild.add_block(next_label.clone()); next = self.alloc_label(); }
                }
                self.fbuild.add_block(missing);
                self.fbuild.add_term(FTerm::Unreachable);
                self.fbuild.add_block(end);
                res.returned = all_returned;
                if all_returned { self.fbuild.add_term(FTerm::Unreachable); }
                res.val = result_tmp;
            }
            AstNode::CodeBlock { exprs } => {
                self.symb_table.enter_scope();
                for expr in exprs {
                    if !self.should_gen(&expr) {
                        continue;
                    }
                    let gend = self.gen_expr(expr.node.clone());
                    res.instrs.extend(gend.instrs);
                    res.returned = gend.returned;
                    res.val = gend.val;
                    res.ftype = gend.ftype;
                    if res.returned { break; }
                }
               
                if !res.returned && self.fbuild.func.is_some() {
                    let dropped = self.symb_table.exit_scope();
                    self.leave_scope_clean(&dropped, Vec::new());
                } else {
                    self.symb_table.exit_scope();
                }
            }
            AstNode::Assignment { name, val, ft } => {
                let source_var = match &*val {
                    AstNode::Variable(var) => Some(var.clone()),
                    _ => None,
                };
                let owner = match &*val {
                    AstNode::Call { func_name, args, idx } => true,
                    AstNode::StructCreate { name, field_vals } => true,
                    AstNode::Variable(var) => self.symb_table.get(var)
                        .map(|(_, sym)| sym.owner && is_move_type(&sym.ftype))
                        .unwrap_or(false),
                    other => false,
                };

                self.need_addr = true;
                self.expected_type = ft.clone();
                let rdat = self.gen_expr(*val);
                self.expected_type = FType::none;
                self.need_addr = false;

                let val = rdat.val.unwrap_or_else(|| {
                    panic!("Internal error: can't get val of \
                        {} assignment", name)
                });
                
                let res_ft = match rdat.ftype {
                    FType::none | FType::nil => ft.clone(),
                    other => other
                };
                res.ftype = res_ft.clone();

                if owner {
                    if let Some(var) = source_var {
                        if let Some(sym) = self.symb_table.get_mut(&var) {
                            sym.1.moved = Some(0);
                        }
                    }
                }

                let mut symb = FSymbol::new(
                    name.clone(), 
                    VarPosition::None, // obsolete, TODO: delete  
                    res_ft.clone()
                );
                symb.owner = owner;

                self.symb_table.newsymb(symb);

                self.fbuild.assign_instr(
                    FValue::new(FVal::VarTmp(name), res_ft.clone()), 
                    res_ft.clone(), 
                    FInstr::Copy(res_ft.clone(), val)
                );
            }
            
            AstNode::Uint(uv) => {
                res.ftype = FType::uint;
                res.val = Some(FValue::new(FVal::UConst(uv), res.ftype.clone()));
            }

            AstNode::Int(iv) => {
                res.ftype = FType::int;
                res.val = Some(FValue::new(FVal::IConst(iv), res.ftype.clone()));
            }

            AstNode::Double(fv) => {
                res.ftype = FType::double;
                res.val = Some(FValue::new(FVal::DoubleConst(fv), res.ftype.clone()));
            }

            AstNode::Single(sv) => {
                res.ftype = FType::single;
                res.val = Some(FValue::new(FVal::SingleConst(sv), res.ftype.clone()));
            }

            AstNode::boolVal(bv) => {
                res.ftype = FType::bool;
                res.val = Some(FValue::new(FVal::UConst(bv as u64), res.ftype.clone()));
            }

            AstNode::I32(iwv) => {
                res.ftype = FType::i32;
                res.val = Some(FValue::new(FVal::IConst(iwv as i64), res.ftype.clone()));
            }

            AstNode::U32(uwv) => {
                res.ftype = FType::u32;
                res.val = Some(FValue::new(FVal::UConst(uwv as u64), res.ftype.clone()));
            }

            AstNode::Ishort(ihv) => {
                res.ftype = FType::ishort;
                res.val = Some(FValue::new(FVal::IConst(ihv as i64), res.ftype.clone()));
            }

            AstNode::Ushort(uhv) => {
                res.ftype = FType::ushort;
                res.val = Some(FValue::new(FVal::UConst(uhv as u64), res.ftype.clone()));
            }

            AstNode::Ibyte(ibv) => {
                res.ftype = FType::ibyte;
                res.val = Some(FValue::new(FVal::IConst(ibv as i64), res.ftype.clone()));
            }

            AstNode::Ubyte(ubv) => {
                res.ftype = FType::ubyte;
                res.val = Some(FValue::new(FVal::UConst(ubv as u64), res.ftype.clone()));
            }

            AstNode::StringLiteral(st) => {
                let st_name = self.new_dslab();
                let len = st.len();

                let items = vec![
                    (FDataItem::Str(st)  , FType::ubyte),
                    (FDataItem::Zeroes(1), FType::ubyte)
                ];

                self.module.add_datadef(FDataDef::new(
                    st_name.clone(), 
                    false, 
                    Some(8), 
                    items
                ));

                let mut symb = FSymbol::new(
                    st_name.clone(),
                    VarPosition::None, // obsolete 
                    FType::strconst
                );
                symb.len = Some(len);
                symb.dsname = Some(st_name.clone());
                self.symb_table.newsymb(symb);

                res.val = Some(FValue::new(FVal::VarGlb(st_name), FType::strconst));
                res.ftype = FType::strconst;
            }
            AstNode::Range { start, end } => {
                let range_ptr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    range_ptr.clone(),
                    FType::Ptr,
                    FInstr::Alloca(8, 16),
                );

                let start_val = match start {
                    Some(bound) => {
                        let gd = self.gen_expr(*bound);
                        self.coerce_uint(gd)
                    }
                    None => FValue::new(FVal::UConst(0), FType::uint),
                };
                self.fbuild.add_instr(FInstr::Store(
                    range_ptr.clone(),
                    start_val,
                    FType::uint,
                ));

                let end_addr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    end_addr.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(
                        range_ptr.clone(),
                        FValue::new(FVal::UConst(8), FType::uint),
                    ),
                );
                let end_val = match end {
                    Some(bound) => {
                        let gd = self.gen_expr(*bound);
                        self.coerce_uint(gd)
                    }
                    // `u64::MAX` is the unbounded-end marker. Slices resolve
                    // it against their source length when they are created.
                    None => FValue::new(FVal::UConst(u64::MAX), FType::uint),
                };
                self.fbuild.add_instr(FInstr::Store(
                    end_addr,
                    end_val,
                    FType::uint,
                ));

                res.ftype = FType::Range;
                res.val = Some(range_ptr);
            }
            AstNode::Array(ft, elems) => {
                let (mut el_size, agg) = match &ft {
                    FType::Struct(sn) => {
                        let paths = self.get_use_paths();
                        let dat = self.struct_tab.get(&sn, &paths).unwrap();
                        (dat.size as u64, Some(sn.clone()))
                    }
                    other => (0, None)
                }; 

                let tmp = self.new_temp(&FType::Ptr);

                let mut total_size: u64 = 0;
                let mut vals = Vec::new();

                for el in elems {
                    if let AstNode::ArrRep(n) = el {
                        let prefix_len = vals.len(); // everything so far
                        for _ in 1..n {
                            vals.extend(vals[0..prefix_len].to_vec());
                        }
                        
                        total_size *= n;

                        continue;
                    };

                    let gd = self.gen_expr(el);
                    vals.push(gd.val.clone().unwrap());
                    if el_size == 0 {
                        el_size = Self::sizeof(&gd.ftype);
                    }
                    total_size += el_size;
                }

                res.ftype = FType::Array(
                    Box::new(ft.clone()),
                    vals.len()
                );

                let align = match el_size {
                    ..5 => 4,
                    5..9 => 8,
                    9.. => 16,
                };

                self.fbuild.assign_instr(
                    tmp.clone(),
                    FType::Ptr,
                    FInstr::Alloca(align, total_size)
                );

                let idx_tmp = self.new_temp(&FType::Ptr);
                for (i, v) in vals.iter().enumerate() { 
                    self.fbuild.assign_instr(
                        idx_tmp.clone(),
                        FType::Ptr,
                        FInstr::BinaryOp(
                            IRBinOp::Add,
                            tmp.clone(), 
                            FValue::new(FVal::UConst(i as u64 * el_size), FType::Usize)
                        )
                    );

                    if let Some(sn) = &agg {
                        // If dense array, rely on libc memcpy or copy if present 
                        let args = vec![
                            (idx_tmp.clone(), FType::Ptr),
                            (v.clone(), FType::Ptr),
                            (FValue::new(FVal::UConst(el_size), FType::uint),
                             FType::uint)
                        ];

                        self.fbuild.add_instr(
                            FInstr::Call(
                                "memcpy".into(),
                                args
                            )
                        );
                        // Original value will be dropped at the end of scope
                    } else {
                        self.fbuild.add_instr(FInstr::Store(
                            idx_tmp.clone(),
                            v.clone(),
                            ft.clone()
                        ));
                    }
                }

                res.val = Some(tmp);
            }
            AstNode::ArrayElem(arr, idx_val) => {
                let old_needaddr = self.need_addr;
                self.need_addr = false;
                let val_dat  = self.gen_expr(*arr);
                let idx_gd   = self.gen_expr(idx_val.node);
                self.need_addr = old_needaddr;

                if idx_gd.ftype == FType::Range {
                    return self.gen_slice_view(val_dat, idx_gd.val.expect("range has no value"));
                }

                // agg - whether element ftype is aggregate (dense array)
                let source_val = val_dat.val.clone().unwrap();
                let (el_ftype, agg, base_val) = match val_dat.ftype {
                    FType::Array(el, _ctr) => {
                        let res = *el.clone();
                        let agg = match &res {
                            FType::Struct(s) => Some(s.clone()),
                            other => None,
                        };
                        (res, agg, source_val)
                    }
                    FType::Slice(el) => {
                        let res = *el.clone();
                        let agg = match &res {
                            FType::Struct(s) => Some(s.clone()),
                            other => None,
                        };
                        let base_addr = self.new_temp(&FType::Ptr);
                        self.fbuild.assign_instr(
                            base_addr.clone(),
                            FType::Ptr,
                            FInstr::Load(source_val, FType::Ptr),
                        );
                        (res, agg, base_addr)
                    }
                    FType::strconst => (FType::ubyte, None, source_val), // byte-wise indexing
                    _other => unreachable!()
                };
                let tmp      = self.new_temp(&el_ftype);

                let el_size  = match &agg {
                    Some(v) => {
                        let paths = self.get_use_paths();
                        let dat = self.struct_tab.get(&v, &paths).unwrap();
                        dat.size as u64
                    } 
                    None => Self::sizeof(&el_ftype)
                };

                let offset = self.new_temp(&FType::Usize);

                self.fbuild.assign_instr(
                    offset.clone(),
                    FType::Usize,
                    FInstr::BinaryOp(
                        IRBinOp::Mul,
                        idx_gd.val.unwrap(),
                        FValue::new(FVal::UConst(el_size), FType::Usize)
                    )
                );

                let addr = self.new_temp(&FType::Ptr);

                self.fbuild.assign_instr(
                    addr.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(
                        base_val,
                        offset.clone()
                    )
                );                
                res.by_addr = self.need_addr || agg.is_some();
                if !res.by_addr {
                    self.fbuild.assign_instr(
                        tmp.clone(),
                        el_ftype.clone(),
                        FInstr::Load(addr.clone(), el_ftype.clone())
                    );
                    res.val   = Some(tmp);
                } else {
                    res.val = Some(addr);
                }

                res.ftype = match agg {
                    Some(nm) => FType::StructPtr(nm),
                    None     => el_ftype
                };
            }
            AstNode::ArraySlice(arr, range) => {
                let old_needaddr = self.need_addr;
                self.need_addr = false;
                let arr_dat = self.gen_expr(*arr);
                let range_dat = self.gen_expr(range.node);
                self.need_addr = old_needaddr;

                let range_ptr = range_dat.val.expect("range expression has no value");
                let (el_ftype, base_ptr, source_len) = match arr_dat.ftype {
                    FType::Array(el, count) => (
                        *el,
                        arr_dat.val.clone().expect("array expression has no value"),
                        FValue::new(FVal::UConst(count as u64), FType::uint),
                    ),
                    FType::Slice(el) => {
                        let view_ptr = arr_dat.val.clone().expect("slice expression has no value");
                        let data_ptr = self.new_temp(&FType::Ptr);
                        self.fbuild.assign_instr(
                            data_ptr.clone(),
                            FType::Ptr,
                            FInstr::Load(view_ptr.clone(), FType::Ptr),
                        );
                        let len_addr = self.new_temp(&FType::Ptr);
                        self.fbuild.assign_instr(
                            len_addr.clone(),
                            FType::Ptr,
                            FInstr::GetAddr(
                                view_ptr,
                                FValue::new(FVal::UConst(8), FType::uint),
                            ),
                        );
                        let len = self.new_temp(&FType::uint);
                        self.fbuild.assign_instr(
                            len.clone(),
                            FType::uint,
                            FInstr::Load(len_addr, FType::uint),
                        );
                        (*el, data_ptr, len)
                    }
                    FType::strconst => {
                        let string_ptr = arr_dat.val.clone().expect("string expression has no value");
                        let len = self.new_temp(&FType::uint);
                        self.fbuild.assign_instr(
                            len.clone(),
                            FType::uint,
                            FInstr::Call("strlen".into(), vec![(string_ptr.clone(), FType::Ptr)]),
                        );
                        (FType::ubyte, string_ptr, len)
                    }
                    other => panic!("cannot slice value of type {}", other),
                };

                let element_size = match &el_ftype {
                    ft if ft.if_struct().is_some() => {
                        let paths = self.get_use_paths();
                        self.struct_tab
                            .get(&ft.if_struct().unwrap(), &paths)
                            .expect("unknown slice element struct")
                            .size as u64
                    }
                    other => Self::sizeof(other),
                };

                let start_addr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    start_addr.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(
                        range_ptr.clone(),
                        FValue::new(FVal::UConst(0), FType::uint),
                    ),
                );
                let start = self.new_temp(&FType::uint);
                self.fbuild.assign_instr(
                    start.clone(),
                    FType::uint,
                    FInstr::Load(start_addr, FType::uint),
                );

                let end_addr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    end_addr.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(
                        range_ptr,
                        FValue::new(FVal::UConst(8), FType::uint),
                    ),
                );
                let raw_end = self.new_temp(&FType::uint);
                self.fbuild.assign_instr(
                    raw_end.clone(),
                    FType::uint,
                    FInstr::Load(end_addr, FType::uint),
                );

                // Resolve an omitted end (`start..`) against the source
                // length. This is a small control-flow diamond so ranges can
                // be stored in variables and still behave correctly.
                let unbounded = self.new_temp(&FType::bool);
                self.fbuild.assign_instr(
                    unbounded.clone(),
                    FType::bool,
                    FInstr::Cmp(
                        IRCmpOp::Eq,
                        FType::uint,
                        raw_end.clone(),
                        FValue::new(FVal::UConst(u64::MAX), FType::uint),
                    ),
                );
                let use_len = self.alloc_label();
                let use_end = self.alloc_label();
                let after_end = self.alloc_label();
                self.fbuild.add_term(FTerm::Branch {
                    cond: unbounded,
                    then_bl: use_len.clone(),
                    else_bl: use_end.clone(),
                });
                let end = self.new_temp(&FType::uint);
                self.fbuild.add_block(use_len);
                self.fbuild.assign_instr(
                    end.clone(),
                    FType::uint,
                    FInstr::Copy(FType::uint, source_len.clone()),
                );
                self.fbuild.add_term(FTerm::Jump(after_end.clone()));
                self.fbuild.add_block(use_end);
                self.fbuild.assign_instr(
                    end.clone(),
                    FType::uint,
                    FInstr::Copy(FType::uint, raw_end),
                );
                self.fbuild.add_term(FTerm::Jump(after_end.clone()));
                self.fbuild.add_block(after_end);

                let offset = self.new_temp(&FType::uint);
                self.fbuild.assign_instr(
                    offset.clone(),
                    FType::uint,
                    FInstr::BinaryOp(
                        IRBinOp::Mul,
                        start.clone(),
                        FValue::new(FVal::UConst(element_size), FType::uint),
                    ),
                );
                let data = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    data.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(base_ptr, offset),
                );

                let view = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    view.clone(),
                    FType::Ptr,
                    FInstr::Alloca(8, 16),
                );
                self.fbuild.add_instr(FInstr::Store(
                    view.clone(),
                    data,
                    FType::Ptr,
                ));
                let view_len_addr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    view_len_addr.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(
                        view.clone(),
                        FValue::new(FVal::UConst(8), FType::uint),
                    ),
                );
                let view_len = self.new_temp(&FType::uint);
                self.fbuild.assign_instr(
                    view_len.clone(),
                    FType::uint,
                    FInstr::BinaryOp(
                        IRBinOp::Sub,
                        end,
                        start.clone(),
                    ),
                );
                self.fbuild.add_instr(FInstr::Store(
                    view_len_addr,
                    view_len,
                    FType::uint,
                ));
                res.ftype = FType::Slice(Box::new(el_ftype));
                res.val = Some(view);
            }
            AstNode::UnaryOp { op, expr } => {
                let old_need_addr = self.need_addr;
                if matches!(op, UnaryOp::AddressOf) { self.need_addr = true; }
                let mut gd = self.gen_expr(*expr);
                self.need_addr = old_need_addr;

                let tmp = self.new_temp(&gd.ftype);
                res.val = Some(tmp.clone());

                match op {
                    UnaryOp::Negate => {
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            gd.ftype.clone(),
                            FInstr::Neg(
                                gd.val.unwrap()
                            )
                        );
                        res.ftype = gd.ftype;
                    }
                    UnaryOp::Not => {
                        self.fbuild.assign_instr(
                            tmp.clone(), 
                            gd.ftype.clone(), 
                            FInstr::BinaryOp(
                                IRBinOp::Xor,
                                gd.val.unwrap(), 
                                FValue::new(FVal::UConst(u64::MAX), gd.ftype.clone())
                            )
                        );
                        res.ftype = gd.ftype;
                    }
                    UnaryOp::LogicalNot => {
                        self.fbuild.assign_instr(
                            tmp.clone(), 
                            gd.ftype.clone(), 
                            FInstr::Cmp(
                                IRCmpOp::Eq,
                                gd.ftype.clone(),
                                gd.val.unwrap(), 
                                FValue::new(FVal::UConst(0), gd.ftype.clone())
                            )
                        );
                        res.ftype = gd.ftype;
                    }
                    UnaryOp::AddressOf => {
                        // doesnt actually do anything since 
                        // struct is already a pointer
                        let res_tmp = self.new_temp(&FType::Ptr);

                        self.fbuild.assign_instr(
                            res_tmp.clone(),
                            FType::Ptr,
                            if matches!(gd.ftype, FType::Struct(_)) || gd.by_addr {
                                FInstr::GetAddr(gd.val.clone().unwrap(), FValue::new(FVal::UConst(0), FType::Usize))
                            } else {
                                FInstr::AddressOfLocal(gd.val.clone().unwrap())
                            }
                        ); 

                        res.ftype = match gd.ftype {
                            FType::Struct(s) => FType::StructPtr(s),
                            other => FType::TypePtr(Box::new(other.clone()))
                        };
                        res.val = Some(res_tmp);
                    }
                    UnaryOp::Deref => {
                        let ftype_exp = match &self.expected_type {
                            FType::none => match gd.ftype {
                                FType::StructPtr(s) | FType::StructHeapPtr(s) => 
                                    FType::Struct(s),
                                FType::TypePtr(t) => *t.clone(),
                                other => panic!("Deref of type {}", other)
                            },
                            other => other.clone(),
                        };
                        if self.need_addr {
                            res.ftype = ftype_exp;
                            res.val = gd.val;
                            res.by_addr = true;
                            return res;
                        }
                        let (ftype_exp, instr) = match &ftype_exp {
                            other if other.if_struct().is_some() => {
                                let sn = other.if_struct().unwrap();
                                
                                (
                                    FType::Struct(sn),
                                    FInstr::Copy(FType::Ptr, gd.val.clone().unwrap())
                                )
                            },
                            other => (
                                other.clone(),
                                FInstr::Load(
                                    gd.val.clone().unwrap(),
                                    other.clone()
                                )
                            ), 
                        };

                        self.fbuild.assign_instr(
                            tmp.clone(),
                            ftype_exp.clone(),
                            instr 
                        );
                        res.ftype = ftype_exp;
                    }
                    other => todo!("unary op {:#?}", other)
                }
            }
            AstNode::BinaryOp { op, left, right } => {
                let old_needaddr = self.need_addr;
                self.need_addr = false;
                let leftd = self.gen_expr(*left);
                let rightd = self.gen_expr(*right);
                self.need_addr = old_needaddr;

                let tmp = self.new_temp(&leftd.ftype);

                let fbop = match op {
                    fparse::BinaryOp::Add => IRBinOp::Add,
                    fparse::BinaryOp::Substract => IRBinOp::Sub, 
                    fparse::BinaryOp::Multiply => IRBinOp::Mul, 
                    fparse::BinaryOp::Divide => IRBinOp::Div, 
                    fparse::BinaryOp::Remainder => IRBinOp::Rem, 
                    fparse::BinaryOp::Compare(cmp_op) => {
                        let val = self.gen_cmp_op(
                            cmp_op, 
                            leftd, 
                            rightd
                        );
                        res.val = Some(val);
                        res.ftype = FType::bool;
                        return res;
                    }
                    other => todo!("{:?}", other)
                };

                self.fbuild.assign_instr(
                    tmp.clone(),
                    leftd.ftype.clone(),
                    FInstr::BinaryOp(
                        fbop,
                        leftd.val.unwrap(),
                        rightd.val.unwrap(),
                    )
                );
                res.val = Some(tmp);
                res.ftype = leftd.ftype.clone();
            }
            AstNode::Intrinsic { intr, val } => {
                let need_addr_old = self.need_addr;
                self.need_addr = false;
                let gend = if matches!(intr, Intrinsic::Sizeof) {
                    if let AstNode::Variable(name) = val.as_ref() {
                        GenData { var: Some(name.clone()), ftype: FType::Generic(name.clone(), Vec::new()), val: None, qtype: None, instrs: Vec::new(), returned: false, by_addr: false }
                    } else { self.gen_expr(*val) }
                } else { self.gen_expr(*val) };
                self.need_addr = need_addr_old;
                
                let ind = self.gen_intrinsic(intr, gend);
                res.ftype = ind.ftype;
                res.val = ind.val;
            }
            AstNode::Variable(var) => { // var name
                let paths = self.get_use_paths();
                if let Some(v) = self.struct_tab.get(&var, &paths) {
                    res.ftype = FType::Struct(v.name.clone());
                    return res;
                };

                if self.symb_table.get(&var).is_none() {
                    if let Some(funcs) = self.func_tab.get_func(&var, &paths) {
                        let function = &funcs[0];
                        res.ftype = function.function_type();
                        res.val = Some(FValue::new(FVal::VarGlb(function.symbol_name(0)), res.ftype.clone()));
                        return res;
                    }
                    if let Some((owner, variant)) = var.rsplit_once("::") {
                        if self.struct_tab.get(owner, &paths).map(|s| s.is_enum() && s.fields.contains_key(variant)).unwrap_or(false) {
                            return self.gen_expr(AstNode::Call { func_name: Box::new(AstNode::string_to_path(&var)), args: vec![], idx: usize::MAX });
                        }
                    }
                }

                let var_dat = self.symb_table.get(&var).unwrap_or_else(|| {
                    panic!("Internal: Can't get variable {}", var)
                });

                res.ftype = var_dat.1.ftype.clone();
                res.val = Some(FValue::new(FVal::VarTmp(var.clone()), res.ftype.clone()));
                res.var = Some(var.clone());
            }
            AstNode::VariableCast { name, target_type } => {
                res.ftype = target_type.clone();
                let og_ft = self.symb_table.get(&name).unwrap().1.ftype.clone();

                if let (FType::Struct(enum_name), target) = (&og_ft, &target_type) {
                    if matches!(target, FType::uint | FType::u32 | FType::ushort | FType::ubyte) {
                        let paths = self.get_use_paths();
                        if let Some(info) = self.struct_tab.get(enum_name, &paths) {
                            if info.is_enum() {
                                let tmp = self.new_temp(target);
                                self.fbuild.assign_instr(tmp.clone(), target.clone(),
                                    FInstr::Load(FValue::new(FVal::VarTmp(name.clone()), og_ft.clone()), target.clone()));
                                res.val = Some(tmp);
                                return res;
                            }
                        }
                    }
                }

                match (&og_ft, &target_type) {
                    (FType::Ptr, FType::StructPtr(_)) | (FType::Ptr, FType::Struct(_)) |
                        (FType::Ptr, FType::StructHeapPtr(_)) | 
                        (FType::StructHeapPtr(_), FType::StructPtr(_)) => {
                        let tmp = self.new_temp(&FType::Ptr);
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::Ptr,
                            FInstr::Copy(
                                FType::Ptr,
                                FValue::new(FVal::VarTmp(name.clone()), FType::Ptr)
                            )
                        );
                        res.val = Some(tmp.clone());
                        return res;
                    }
                    _other => {}
                };

                let ft_src = og_ft.clone();

                let tmp = self.new_temp(&target_type);
                
                self.fbuild.assign_instr(
                    tmp.clone(),
                    target_type.clone(),
                    FInstr::Cast(
                        FValue::new(FVal::VarTmp(name.clone()), og_ft.clone()),
                        og_ft.clone(),
                        target_type.clone()
                    )
                );

                res.val = Some(tmp);
            }
            AstNode::ExprCast { expr, target_type } => {
                res.ftype = target_type.clone();
                let gd = self.gen_expr(*expr);
                if let (FType::Struct(enum_name), target) = (&gd.ftype, &target_type) {
                    if matches!(target, FType::uint | FType::u32 | FType::ushort | FType::ubyte) {
                        let paths = self.get_use_paths();
                        if let Some(info) = self.struct_tab.get(enum_name, &paths) {
                            if info.is_enum() {
                                let tmp = self.new_temp(target);
                                self.fbuild.assign_instr(tmp.clone(), target.clone(),
                                    FInstr::Load(gd.val.clone().unwrap(), target.clone()));
                                res.val = Some(tmp);
                                return res;
                            }
                        }
                    }
                }
                match (&gd.ftype, &target_type) {
                    (FType::Ptr, FType::StructPtr(_)) | (FType::Ptr, FType::Struct(_)) |
                        (FType::Ptr, FType::StructHeapPtr(_)) |
                        (FType::StructHeapPtr(_), FType::StructPtr(_)) => {
                        res.val = gd.val.clone();
                        return res;
                    }
                    _other => {}
                };
                let tmp = self.new_temp(&target_type);

                self.fbuild.assign_instr(
                    tmp.clone(), 
                    target_type.clone(),
                    FInstr::Cast(
                        gd.val.unwrap(),
                        gd.ftype.clone(),
                        target_type.clone()
                    ) 
                );

                res.ftype = target_type;
                res.val = Some(tmp);
            }
            AstNode::Reassignment { name, idx, newval } => {
                self.need_addr = true;
                let leftdat = self.gen_expr(*name);
                self.need_addr = false;
                let val = leftdat.val.expect(
                    "expected value for left side",
                );
                
                let gd = self.gen_expr(newval.node);

                match (leftdat.ftype, &gd.ftype) {
                    (other, FType::Struct(_)) if leftdat.by_addr => {
                        self.gen_array_store(
                            &gd.ftype, 
                            None, 
                            &gd.val.unwrap(),
                            &val
                        ); 
                    }
                    (other, _) if leftdat.by_addr => {
                        // type dst val 
                        self.fbuild.add_instr(FInstr::Store(
                            val.clone(),
                            gd.val.expect("Internal: can't get reas value"),
                            gd.ftype.clone()
                        ));
                    }
                    (_other, _) => {
                        self.fbuild.assign_instr(
                            val.clone(),
                            gd.ftype.clone(),
                            FInstr::Copy(
                                gd.ftype.clone(),
                                gd.val.unwrap_or_else(|| {
                                    panic!("Internal: can't get reas value")
                                })   
                            )
                        );
                    }
                }

                res.val = Some(val);
                res.ftype = gd.ftype;
            }
            AstNode::IfStatement { cond, if_true, if_false } => {
                let cond_gd = self.gen_expr(cond.node);

                let cond_val = cond_gd.val.clone().unwrap();

                let true_lab  = self.alloc_label();
                let false_lab = self.alloc_label();
                let endif     = self.alloc_label();

                let false_to = if if_false.is_some() {
                    false_lab.clone()
                } else {
                    endif.clone()
                };

                self.fbuild.add_term(FTerm::Branch { 
                    cond: cond_val.clone(), 
                    then_bl: true_lab.clone(), 
                    else_bl: false_to.clone(),
                });

                self.fbuild.add_block(true_lab);

                let true_gd = self.gen_expr(if_true.node);
                res.instrs.extend(true_gd.instrs);
                if !true_gd.returned { 
                    self.fbuild.add_term(FTerm::Jump(endif.clone()));
                }

                if let Some(n) = if_false {
                    self.fbuild.add_block(false_lab);
                    let false_gd = self.gen_expr(n.node);
                    res.returned = true_gd.returned && false_gd.returned;
                    res.instrs.extend(false_gd.instrs);
                    if !false_gd.returned { self.fbuild.add_term(FTerm::Jump(endif.clone())); }
                }

                self.fbuild.add_block(endif);
                if res.returned { self.fbuild.add_term(FTerm::Unreachable); }

                // TODO: if returning smth, like in rust
            }
            AstNode::WhileLoop { cond, body } => {
                let loop_block = self.alloc_label();
                self.loop_conts.push(loop_block.clone());

                self.fbuild.add_term(FTerm::Jump(loop_block.clone()));
                self.fbuild.add_block(loop_block.clone());
                
                let end     = self.alloc_label();
                self.loop_exits.push(end.clone());
                let body_lbl = self.alloc_label();

                let cond_gd = self.gen_expr(cond.node);

                let cond_val = cond_gd.val.clone().unwrap(); 

                self.fbuild.add_term(FTerm::Branch { 
                    cond: cond_val.clone(), 
                    then_bl: body_lbl.clone(), 
                    else_bl: end.clone() 
                });

                self.fbuild.add_block(body_lbl);

                let body_gd = self.gen_expr(body.node);
                if !body_gd.returned {
                    self.fbuild.add_term(FTerm::Jump(loop_block));
                }

                self.fbuild.add_block(end);

                self.loop_exits.pop();
                self.loop_conts.pop();
            }
            AstNode::ForLoop { itervar, iter_upd, iter_cond, body } => {
                let _itervar_gd = self.gen_expr(itervar.node);

                let loop_block = self.alloc_label();
                let body_block = self.alloc_label();
                let end_block = self.alloc_label();

                self.loop_conts.push(loop_block.clone());
                self.loop_exits.push(end_block.clone());

                self.fbuild.add_term(FTerm::Jump(loop_block.clone()));
                self.fbuild.add_block(loop_block.clone());

                let iter_cond_gd = self.gen_expr(iter_cond.node);

                self.fbuild.add_term(FTerm::Branch { 
                    cond: iter_cond_gd.val.unwrap(), 
                    then_bl: body_block.clone(), 
                    else_bl: end_block.clone() 
                });

                self.fbuild.add_block(body_block);
                let body_gd = self.gen_expr(body.node);
                let _iter_upd_gd = self.gen_expr(iter_upd.node);  
                if !body_gd.returned {
                    self.fbuild.add_term(FTerm::Jump(loop_block));
                }

                self.fbuild.add_block(end_block);

                self.loop_exits.pop();
                self.loop_conts.pop();
            }
            AstNode::BreakLoop => {
                let exit = self.loop_exits.last().unwrap().clone();

                self.fbuild.add_term(FTerm::Jump(exit));
                
                let blk_name = self.alloc_label();
                self.fbuild.add_block(blk_name); // making qbe stfu
            }
            AstNode::ContinueLoop => {
                let tgt = self.loop_conts.last().unwrap().clone();

                self.fbuild.add_term(FTerm::Jump(tgt));
                
                let blk_name = self.alloc_label();
                self.fbuild.add_block(blk_name); // making qbe stfu
            }
            AstNode::ExternedFunc { name, args, ret_type, public, real_name } => {
            }
            AstNode::Module { name , node } => {
                let old_mod = self.curmod.clone();
                self.curmod = match old_mod.as_str() {
                    "main" => name.clone(),
                    other => format!("{}::{}", other, name),
                };

                self.gen_expr(node.node);

                self.curmod = old_mod;
            }
            AstNode::Structure { name, fields: _, public: _, attrs } => {
                // Struct typedefs are emitted once up front so monomorphized
                // generic instances that do not have an AST node get a layout too.
            }
            AstNode::StructCreate { name, field_vals } => {
                let name_st = name.path_to_string();
                
                let paths = self.get_use_paths();

                let struct_dat = self.struct_tab.get(&name_st, &paths)
                    .expect("Can't get struct info")
                    .clone();

                let align = match struct_dat.max_alignment {
                    ..5  => 4,
                    5..9 => 8,
                    9..  => 16,
                };

                let alloc_instr = FInstr::Alloca(align, struct_dat.size as u64);
               
                let res_tmp = self.new_temp(&FType::Ptr);
                res.val = Some(res_tmp.clone());
                res.ftype = FType::Struct(struct_dat.name.clone());

                self.fbuild.assign_instr(
                    res_tmp.clone(),
                    FType::Ptr, 
                    alloc_instr
                ); 
               
                let field_tmp = self.new_temp(&FType::Ptr);

                for (k, v) in field_vals {
                    let field_info = struct_dat.fields
                        .get(&k)
                        .unwrap();

                    self.fbuild.assign_instr(
                        field_tmp.clone(),
                        FType::Ptr,
                        FInstr::BinaryOp(
                            IRBinOp::Add,
                            res_tmp.clone(), 
                            FValue::new(
                                FVal::UConst(field_info.offset as u64),
                                FType::Usize
                            )
                        )
                    );   

                    let gd = self.gen_expr(*v);
                    match &field_info.ftype {
                        FType::Array(el, ct) if *ct != 0 => {
                            let tot_size = 
                                el.size(Some(self.flags.target))
                                * (*ct as u64);
                            let args = vec![
                                (field_tmp.clone(), FType::Ptr), // dst 
                                (gd.val.unwrap(), FType::Ptr), // src 
                                (FValue::new(
                                    FVal::UConst(tot_size),
                                    FType::Usize
                                ), FType::Usize), // len 
                            ];

                            self.fbuild.add_instr(FInstr::Call(
                                "memcpy".into(),
                                args,
                            ));
                        }
                        FType::Struct(snm) => {
                            let tot_size = {
                                let paths = self.get_use_paths();
                                let struct_info = self.struct_tab.get(snm, &paths)
                                    .expect(&format!("Unknown struct {}", snm));
                                struct_info.size as u64
                            };

                            let args = vec![
                                (field_tmp.clone(), FType::Ptr), // dst 
                                (gd.val.unwrap(), FType::Ptr), // src 
                                (FValue::new(
                                    FVal::UConst(tot_size),
                                    FType::Usize
                                ),
                                FType::Usize), // len 
                            ];

                            self.fbuild.add_instr(FInstr::Call(
                                "memcpy".into(),
                                args,
                            ));
                        }
                        other => {
                            self.fbuild.add_instr(FInstr::Store(
                                field_tmp.clone(),
                                gd.val.unwrap(),
                                gd.ftype, 
                            ));
                        }
                    } 
                }
            }
            AstNode::StructFieldAddr { val, field_name } => {
                res.by_addr = true;

                let gd = self.gen_expr(val.node);
                let tmp = self.new_temp(&FType::Ptr);
                let paths = self.get_use_paths();
                
                let struct_name = match gd.ftype.if_struct() {
                    Some(s) => s.to_owned(),
                    None => panic!("Unexpected non-struct type {:?}", gd.ftype)
                };

                let struct_info = self.struct_tab.get(&struct_name, &paths)
                    .expect("Internal: can't get struct info");

                let field_info = struct_info.fields.get(&field_name)
                    .expect("Internal: can't get field info for struct");


                self.fbuild.assign_instr(
                    tmp.clone(),
                    FType::Ptr,
                    FInstr::BinaryOp(
                        IRBinOp::Add,
                        gd.val.clone().expect("Internal: expected value"),
                        FValue::new(
                            FVal::UConst(field_info.offset as u64),
                            FType::Usize,
                        )
                    )
                );
                res.val = Some(tmp.clone());

                let is_emb = matches!(field_info.ftype, FType::Struct(_))
                    || matches!(field_info.ftype, FType::Array(_, ct) if ct > 0);

                if !self.need_addr && !is_emb {
                    let load_tmp = self.new_temp(&field_info.ftype);
                    res.val = Some(load_tmp.clone());

                    self.fbuild.assign_instr(
                        load_tmp.clone(),
                        field_info.ftype.clone(),
                        FInstr::Load(
                            tmp.clone(),
                            field_info.ftype.clone(),
                        )
                    );
                    res.by_addr = self.need_addr;
                }
                res.ftype = field_info.ftype.clone();
            }
            AstNode::StructImpl { name, body, Trait } => {
                if name.get_generics().is_empty() {
                let _gd = self.gen_expr(body.node);
            }
            }
            AstNode::MethodCall { name, args, idx } => {
                let first_arg = args.get(0).expect("Expected self");
                let cur_line = first_arg.line;

                let var_name = match &first_arg.node {
                    AstNode::Variable(s) => s.clone(),
                    other => unreachable!("{:?}", other)
                };

                let ft = self.symb_table
                    .get(&var_name)
                    .expect(&format!("Can't get symbol {}",
                            var_name));

                let self_ft = ft.1.ftype.clone();
                let struct_name = self_ft
                            .if_struct()
                            .expect(&format!("Expected struct, found {}",
                                    self_ft));

                let paths = self.get_use_paths();
                if self.struct_tab.get(&struct_name, &paths).and_then(|s| s.fields.get(&name.path_to_string()).cloned()).is_some() {
                    return self.gen_expr(AstNode::CallValue {
                        callee: Box::new(AstNode::StructFieldAddr { val: Box::new(first_arg.clone()), field_name: name.path_to_string() }),
                        args: args[1..].to_vec(),
                    });
                }

                let func_name = format!("{}::{}", struct_name, name.path_to_string());

                let mut res_args = Vec::new();
                let first = match self_ft {
                    FType::StructHeapPtr(st) => {
                        AstRoot::new(
                            AstNode::VariableCast { 
                                name: var_name, 
                                target_type: FType::StructPtr(st) 
                            },
                            cur_line
                        )
                    }
                    FType::Struct(st) => {
                        AstRoot::new(
                            AstNode::UnaryOp { 
                                op: UnaryOp::AddressOf, 
                                expr: Box::new(first_arg.node.clone())
                            },
                            cur_line
                        )
                    }
                    other => first_arg.clone()
                };
                res_args.push(first);
                res_args.extend_from_slice(&args[1..]);

                let call_node = AstNode::Call { 
                    func_name: Box::new(
                        AstNode::string_to_path(&func_name)
                    ), 
                    args: res_args, 
                    idx: idx 
                };

                res = self.gen_expr(call_node);
            }
            AstNode::Usemod { name, alias } => {
                self.usedmods.push(alias.map(|a| format!("{}={}", a, name.path_to_string())).unwrap_or(name.path_to_string()));
            }
            AstNode::Trait { name, body, public } => {

            }
            AstNode::none => {}
            other => {
                panic!("can't generate yet for {:#?}", other);
            }
        }
        if let Some(f) = self.fbuild.pop_func() {
            self.local_funcs.insert(f.name.clone());
            self.module.add_func(f);
        };
        if self.should_push {
            for (_idx, v) in res.instrs.drain(..).enumerate() {
                self.fbuild.add_instr(v);
            }
        }
        return res;
    }

    fn abi_args(args: &[FuncArg]) -> Vec<FuncArg> {
        let mut result = Vec::new();
        for arg in args {
            match &arg.ftype {
                FType::Variadic(el) if matches!(**el, FType::none) => {},
                FType::Variadic(el) => {
                    result.push(FuncArg::new(arg.name.clone(), FType::Array(el.clone(), 0)));
                    result.push(FuncArg::new(format!("__va_len_{}", arg.name), FType::uint));
                }
                _ => result.push(arg.clone()),
            }
        }
        result
    }

    fn lower_call_args(&mut self, args: &[AstRoot], params: &[FType], ret: &FType)
        -> (Vec<(FValue, FType)>, Vec<FType>, Option<usize>) {
        let (fixed, tail) = FType::variadic_parts(params);
        let mut values = Vec::new();
        let mut actual_types = Vec::new();
        if let FType::Struct(name) = ret {
            let (size, align) = self.get_struct_size(name);
            let ptr = self.new_temp(&FType::Ptr);
            self.fbuild.assign_instr(ptr.clone(), FType::Ptr, FInstr::Alloca(if align <= 4 { 4 } else if align <= 8 { 8 } else { 16 }, size as u64));
            values.push((ptr, FType::Ptr));
        }
        let hidden = values.len();
        let typed_tail = tail.filter(|t| !matches!(t, FType::none));
        let pack = typed_tail.map(|el| {
            let ptr = self.new_temp(&FType::Ptr);
            let size = el.size(None) * (args.len() - fixed) as u64;
            self.fbuild.assign_instr(ptr.clone(), FType::Ptr, FInstr::Alloca(8, size.max(1)));
            ptr
        });
        for (i, arg) in args.iter().enumerate() {
            let expected = if i < fixed { &params[i] } else { tail.unwrap() };
            self.expected_type = expected.clone();
            let old_addr = std::mem::replace(&mut self.need_addr, false);
            let gd = self.gen_expr(arg.node.clone());
            self.need_addr = old_addr;
            self.expected_type = FType::none;
            if is_move_type(expected) || matches!(expected, FType::Generic(_, _)) && is_move_type(&gd.ftype) {
                if let Some(var) = &gd.var {
                    if let Some((_, symbol)) = self.symb_table.get_mut(var) { symbol.moved = Some(0); }
                }
            }
            actual_types.push(gd.ftype.clone());
            let mut val = gd.val.expect("checked call argument has no value");
            let mut ft = gd.ftype;
            if i >= fixed && matches!(tail, Some(FType::none)) {
                let promoted = ft.c_promoted();
                if promoted != ft {
                    let tmp = self.new_temp(&promoted);
                    self.fbuild.assign_instr(tmp.clone(), promoted.clone(), FInstr::Cast(val, ft, promoted.clone()));
                    val = tmp;
                    ft = promoted;
                }
            }
            if i >= fixed && typed_tail.is_some() {
                let addr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(addr.clone(), FType::Ptr, FInstr::GetAddr(pack.clone().unwrap(),
                    FValue::new(FVal::UConst(((i - fixed) as u64) * ft.size(None)), FType::uint)));
                self.fbuild.add_instr(FInstr::Store(addr, val, ft));
            } else {
                // Snapshot mutable locals so evaluation of later arguments cannot change earlier ones.
                if gd.var.is_some() && !matches!(ft, FType::Struct(_)) {
                    let tmp = self.new_temp(&ft);
                    self.fbuild.assign_instr(tmp.clone(), ft.clone(), FInstr::Copy(ft.clone(), val));
                    val = tmp;
                }
                values.push((val, ft));
            }
        }
        if let Some(el) = typed_tail {
            values.push((pack.unwrap(), FType::Array(Box::new(el.clone()), 0)));
            values.push((FValue::new(FVal::UConst((args.len() - fixed) as u64), FType::uint), FType::uint));
        }
        (values, actual_types, if matches!(tail, Some(FType::none)) { Some(fixed + hidden) } else { None })
    }

    fn gen_func(&mut self, name: &AstNode, args: Vec<FuncArg>, 
            ret_type: FType, body: Box<AstNode>, over_idx: usize, public: bool)  {
        let mut res_args = Self::abi_args(&args);
        let mut ret_mir_type = ret_type.clone();
        match &ret_type {
            FType::Struct(snm) => {
                let argdat = FuncArg::new(
                    "__hidden_sret".into(), 
                    FType::StructPtr(snm.clone())
                );
                res_args.insert(0, argdat);
                ret_mir_type = FType::StructPtr(snm.clone());
            }
            other => {}
        }

        self.symb_table.push_funcargs(args.clone());
        self.fbuild.args_passed = res_args.clone();

        let mut args_mir = Vec::new();
        for arg in &res_args {
            args_mir.push((
                FValue::new(FVal::VarTmp(arg.name.to_owned()), arg.ftype.clone()),
                arg.ftype.clone()
            ));
        }

        let mname = name.path_to_segs().join("_");
        let mut func = FFunction::new(
            format!("{}_{}", mname, over_idx),
            public || self.flags.library,
            args_mir, 
            ret_mir_type,
            FFunctionKind::Local
        );

        let start_blk = FBlock::new("start".into());
        func.add_blk(start_blk);

        self.fbuild.add_func(func, res_args.clone());
        self.fbuild.ready = false;
        self.should_push = false;
        {
            let body_instrs = {
                let instrs = {
                    let bgd = self.gen_expr(*body).clone();
                    bgd.instrs.clone()
                };
                instrs
            };

            for instr in body_instrs {
                self.fbuild.add_instr(instr);
            }
        }

        self.should_push = true;
        self.fbuild.ready = true;
        self.fbuild.args_passed.clear();
    }

    /// Recompute call IDs in a concrete body imported from another compilation unit.
    fn analyze_specialization(&mut self, root: &AstRoot) {
        let mut table = (*self.func_tab).clone();
        if let Some(signature) = fparse::FuncDat::new_from_astn(&root.node) {
            table.ft.insert(signature.name.path_to_string(), vec![signature]);
        }
        let (tx, rx) = std::sync::mpsc::channel();
        let mut analyzer = crate::seman::seman::SemAn::new(self.flags.permissive, Arc::new(table),
            "<generic specialization>".into(), self.struct_tab.clone(), self.flags.target, self.trait_tab.clone());
        // Use the definition's namespace for visibility and unqualified body calls.
        let owner = root.node.get_func_name().rsplit_once("::").map(|(m,_)| m.to_owned()).unwrap_or_default();
        let owner = owner.rsplit_once("::").map(|(m,_)| m).unwrap_or(&owner).to_owned();
        analyzer.set_module(owner);
        analyzer.analyze(Arc::new(vec![root.clone()]), &tx).ok();
        drop(tx);
        self.specialization_errors.extend(rx.into_iter().filter(|m| matches!(m.level, crate::logger::logger::LogLevel::Error(_))));
        self.matched_overloads.extend(analyzer.matched_overloads);
    }

    /// Generate or reference a monomorphized function.
    fn gen_generic_func(&mut self, fname: &str, args_ft: Vec<FType>,
        ret_ft: &FType) -> String {

        let mut f_ast = self.genfuncs.get(fname)
            .expect(&format!("Internal: Expected generic function {}!", fname))
            .clone();

        let new_name = match &mut f_ast.node {
            AstNode::Function { name, args, ret_type, body, public } => {
                let generics = name.get_generics();
                let mut new_name_suf = name.path_to_string();
                for ft in args_ft.iter().take(generics.len()) {
                    let ft_name = FType::rm_prefix(&format!("{}", ft));

                    new_name_suf.push_str(&format!("::{}", ft_name));
                }
                let new_name_astn = AstNode::string_to_path(&new_name_suf);
                *name = Box::new(new_name_astn.clone());

                let fixed = if matches!(args.last().map(|a| &a.ftype), Some(FType::Variadic(_))) {
                    args.len() - 1
                } else { args.len() };
                for (idx, new_ft) in args_ft.iter().take(fixed).enumerate() {
                    args[idx].ftype = new_ft.clone();
                }

                *ret_type = ret_ft.clone();

                new_name_astn.path_to_segs()
            }
            other => unreachable!("{}: Generic func expected, found {:?}", 
                f_ast.line, other)
        };

        let mut res = new_name.join("_");
        let canonical = f_ast.node.get_func_name();
        if let Some(signature) = fparse::FuncDat::new_from_astn(&f_ast.node) {
            self.specialization_signatures.push(signature);
        }
        let claimed = self.prev_gen.write().unwrap().insert(canonical.clone());
        if claimed {
            self.owned_generics.insert(canonical);
            self.deffered_gen.push(f_ast);
        }

        res.push_str("_0"); // overload 0 
        res
    }

    fn new_temp(&mut self, ft: &FType) -> FValue {
        let name = format!("tmp_{}", self.tmp_ctr);
        self.tmp_ctr += 1;
        FValue::new(FVal::VarTmp(name), ft.clone())
    }

    fn coerce_uint(&mut self, gd: GenData) -> FValue {
        let value = gd.val.expect("range bound has no value");
        if gd.ftype == FType::uint {
            return value;
        }
        let value = match gd.ftype {
            FType::ibyte | FType::ishort | FType::i32 => {
                let widened = self.new_temp(&FType::int);
                self.fbuild.assign_instr(
                    widened.clone(),
                    FType::int,
                    FInstr::Cast(value, gd.ftype.clone(), FType::int),
                );
                widened
            }
            _ => value,
        };
        let source_type = match gd.ftype {
            FType::ibyte | FType::ishort | FType::i32 => FType::int,
            other => other,
        };
        let tmp = self.new_temp(&FType::uint);
        self.fbuild.assign_instr(
            tmp.clone(),
            FType::uint,
            FInstr::Cast(value, source_type, FType::uint),
        );
        tmp
    }

    fn gen_slice_view(&mut self, arr_dat: GenData, range_ptr: FValue) -> GenData {
        let mut res = GenData::new();
        let (el_ftype, base_ptr, source_len) = match arr_dat.ftype {
            FType::Array(el, count) => (
                *el,
                arr_dat.val.clone().expect("array expression has no value"),
                FValue::new(FVal::UConst(count as u64), FType::uint),
            ),
            FType::Slice(el) => {
                let view_ptr = arr_dat.val.clone().expect("slice expression has no value");
                let data_ptr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    data_ptr.clone(),
                    FType::Ptr,
                    FInstr::Load(view_ptr.clone(), FType::Ptr),
                );
                let len_addr = self.new_temp(&FType::Ptr);
                self.fbuild.assign_instr(
                    len_addr.clone(),
                    FType::Ptr,
                    FInstr::GetAddr(
                        view_ptr,
                        FValue::new(FVal::UConst(8), FType::uint),
                    ),
                );
                let len = self.new_temp(&FType::uint);
                self.fbuild.assign_instr(
                    len.clone(),
                    FType::uint,
                    FInstr::Load(len_addr, FType::uint),
                );
                (*el, data_ptr, len)
            }
            FType::strconst => {
                let string_ptr = arr_dat.val.clone().expect("string expression has no value");
                let len = self.new_temp(&FType::uint);
                self.fbuild.assign_instr(
                    len.clone(),
                    FType::uint,
                    FInstr::Call("strlen".into(), vec![(string_ptr.clone(), FType::Ptr)]),
                );
                (FType::ubyte, string_ptr, len)
            }
            other => panic!("cannot slice value of type {}", other),
        };

        let element_size = match &el_ftype {
            ft if ft.if_struct().is_some() => {
                let paths = self.get_use_paths();
                self.struct_tab
                    .get(&ft.if_struct().unwrap(), &paths)
                    .expect("unknown slice element struct")
                    .size as u64
            }
            other => Self::sizeof(other),
        };

        let start_addr = self.new_temp(&FType::Ptr);
        self.fbuild.assign_instr(
            start_addr.clone(),
            FType::Ptr,
            FInstr::GetAddr(
                range_ptr.clone(),
                FValue::new(FVal::UConst(0), FType::uint),
            ),
        );
        let start = self.new_temp(&FType::uint);
        self.fbuild.assign_instr(
            start.clone(),
            FType::uint,
            FInstr::Load(start_addr, FType::uint),
        );
        let end_addr = self.new_temp(&FType::Ptr);
        self.fbuild.assign_instr(
            end_addr.clone(),
            FType::Ptr,
            FInstr::GetAddr(
                range_ptr,
                FValue::new(FVal::UConst(8), FType::uint),
            ),
        );
        let raw_end = self.new_temp(&FType::uint);
        self.fbuild.assign_instr(
            raw_end.clone(),
            FType::uint,
            FInstr::Load(end_addr, FType::uint),
        );

        let unbounded = self.new_temp(&FType::bool);
        self.fbuild.assign_instr(
            unbounded.clone(),
            FType::bool,
            FInstr::Cmp(
                IRCmpOp::Eq,
                FType::uint,
                raw_end.clone(),
                FValue::new(FVal::UConst(u64::MAX), FType::uint),
            ),
        );
        let use_len = self.alloc_label();
        let use_end = self.alloc_label();
        let after_end = self.alloc_label();
        self.fbuild.add_term(FTerm::Branch {
            cond: unbounded,
            then_bl: use_len.clone(),
            else_bl: use_end.clone(),
        });
        let end = self.new_temp(&FType::uint);
        self.fbuild.add_block(use_len);
        self.fbuild.assign_instr(
            end.clone(),
            FType::uint,
            FInstr::Copy(FType::uint, source_len),
        );
        self.fbuild.add_term(FTerm::Jump(after_end.clone()));
        self.fbuild.add_block(use_end);
        self.fbuild.assign_instr(
            end.clone(),
            FType::uint,
            FInstr::Copy(FType::uint, raw_end),
        );
        self.fbuild.add_term(FTerm::Jump(after_end.clone()));
        self.fbuild.add_block(after_end);

        let offset = self.new_temp(&FType::uint);
        self.fbuild.assign_instr(
            offset.clone(),
            FType::uint,
            FInstr::BinaryOp(
                IRBinOp::Mul,
                start.clone(),
                FValue::new(FVal::UConst(element_size), FType::uint),
            ),
        );
        let data = self.new_temp(&FType::Ptr);
        self.fbuild.assign_instr(
            data.clone(),
            FType::Ptr,
            FInstr::GetAddr(base_ptr, offset),
        );
        let view = self.new_temp(&FType::Ptr);
        self.fbuild.assign_instr(
            view.clone(),
            FType::Ptr,
            FInstr::Alloca(8, 16),
        );
        self.fbuild.add_instr(FInstr::Store(view.clone(), data, FType::Ptr));
        let view_len_addr = self.new_temp(&FType::Ptr);
        self.fbuild.assign_instr(
            view_len_addr.clone(),
            FType::Ptr,
            FInstr::GetAddr(
                view.clone(),
                FValue::new(FVal::UConst(8), FType::uint),
            ),
        );
        let view_len = self.new_temp(&FType::uint);
        self.fbuild.assign_instr(
            view_len.clone(),
            FType::uint,
            FInstr::BinaryOp(IRBinOp::Sub, end, start),
        );
        self.fbuild.add_instr(FInstr::Store(view_len_addr, view_len, FType::uint));
        res.ftype = FType::Slice(Box::new(el_ftype));
        res.val = Some(view);
        res
    }

    fn new_dslab(&mut self) -> String {
        let name = format!("dsval_{}", self.dslbl_ctr);
        self.dslbl_ctr += 1;
        name
    }

    fn gen_cmp_op(&mut self, cmp_op: CmpOp, op1: GenData, op2: GenData)
            -> FValue {
        let val1 = op1.val.unwrap();
        let val2 = op2.val.unwrap();

        if let Some(struct_name) = op1.ftype.if_struct() {
            let method = match cmp_op {
                CmpOp::Eq | CmpOp::Ne => "eq",
                CmpOp::Ge => "ge",
                CmpOp::G => "gt",
                CmpOp::Le => "le",
                CmpOp::L => "lt",
            };
            let called = self.new_temp(&FType::bool);
            self.fbuild.assign_instr(
                called.clone(),
                FType::bool,
                FInstr::Call(
                    format!("{}_{}_0", struct_name.replace("::", "_"), method),
                    vec![(val1, FType::Ptr), (val2, FType::Ptr)],
                ),
            );
            if matches!(cmp_op, CmpOp::Ne) {
                let negated = self.new_temp(&FType::bool);
                self.fbuild.assign_instr(
                    negated.clone(),
                    FType::bool,
                    FInstr::Cmp(
                        IRCmpOp::Eq,
                        FType::bool,
                        called,
                        FValue::new(FVal::UConst(0), FType::bool),
                    ),
                );
                return negated;
            }
            return called;
        }

        if op1.ftype == FType::strconst {
            let func_tmp = self.new_temp(&FType::i32);
            let args = vec![
                (val1.clone(), FType::Ptr), 
                (val2.clone(), FType::Ptr)
            ];
            self.fbuild.assign_instr(
                func_tmp.clone(),
                FType::i32,
                FInstr::Call("strcmp".into(), args) // libc
            ); 

            let tmp  = self.new_temp(&FType::bool);
            self.fbuild.assign_instr(
                tmp.clone(), 
                FType::bool,
                FInstr::Cmp(
                    match cmp_op {
                        CmpOp::Eq => IRCmpOp::Eq, CmpOp::Ne => IRCmpOp::Ne,
                        CmpOp::G => IRCmpOp::Gt, CmpOp::Ge => IRCmpOp::Ge,
                        CmpOp::L => IRCmpOp::Lt, CmpOp::Le => IRCmpOp::Le,
                    },
                    FType::i32,
                    func_tmp,
                    FValue::new(FVal::IConst(0), FType::i32)
                )
            );
            return tmp;
        }

        let mir_cmp = match cmp_op {
            CmpOp::Eq => IRCmpOp::Eq,
            CmpOp::Ne => IRCmpOp::Ne,

            CmpOp::G  => IRCmpOp::Gt,
            CmpOp::Ge => IRCmpOp::Ge,
            CmpOp::L  => IRCmpOp::Lt,
            CmpOp::Le => IRCmpOp::Le,
        };

        let instr = FInstr::Cmp(
            mir_cmp,
            op1.ftype,
            val1, 
            val2
        );

        let tmp = self.new_temp(&FType::bool);
        self.fbuild.assign_instr(
            tmp.clone(),
            FType::bool,
            instr
        );

        tmp
    }

    /// Calls destructors for dropped structs. Doesnt drop those passed as args
    fn leave_scope_clean(&mut self, dropped: &Vec<FSymbol>, except: Vec<FValue>) {

        let mut full_except: Vec<FValue> = self.fbuild.args_passed.iter().map(|a| {
            FValue::new(FVal::VarTmp(a.name.clone()), a.ftype.clone())
        }).collect();

        full_except.extend(except);

        for s in dropped {
            self.try_drop(s, &full_except);
        }
    }

    /// Attempts to drop value and returns whether it was actually dropped in result 
    fn try_drop(&mut self, s: &FSymbol, excepts: &Vec<FValue>) -> bool {
        let paths = self.get_use_paths();
        if !s.owner || s.moved.is_some() {
            return false;
        }     
        if excepts.iter().any(|v| {
            *v == FValue::new(FVal::VarTmp(s.name.clone()), s.ftype.clone())
        }) {
            return false;
        }

        let mut args: Vec<(FValue, FType)> = Vec::new();

        match &s.ftype {
            FType::Struct(st) | FType::StructPtr(st) => {
                let drop_funcname = format!("{}::drop", st);

                if self.func_tab.get_func(&drop_funcname, &paths).is_some() {
                    args.push((
                        FValue::new(FVal::VarTmp(s.name.clone()), s.ftype.clone()), 
                        FType::Ptr 
                    ));

                    self.fbuild.add_instr(FInstr::Call(
                        format!("{}_0", drop_funcname.replace("::", "_")),
                        args.clone(),
                    ));
                }

                if let Some(si) = self.struct_tab.get(st, &paths) {
                    if si.attrs.contains(&fparse::Attr::Heap) {
                        args.push((
                            FValue::new(FVal::VarTmp(s.name.clone()), s.ftype.clone()),
                            FType::Ptr
                        ));

                        self.fbuild.add_instr(FInstr::Call(
                            "free".to_owned(),
                            args,
                        ));
                    }
                }
                return true;
            }
            // heap ptr 
            other if other.if_struct().is_some() => {
                let st = other.if_struct().unwrap();
                let drop_funcname = format!("{}::drop", st);

                args.push((
                    FValue::new(FVal::VarTmp(s.name.clone()), FType::Ptr),
                    FType::Ptr
                ));

                if self.func_tab.get_func(&drop_funcname, &paths).is_some() {
                    self.fbuild.add_instr(FInstr::Call(
                        format!("{}_0", drop_funcname.replace("::", "_")),
                        args.clone(),
                    ));
                }

                self.fbuild.add_instr(FInstr::Call(
                    "free".to_owned(),
                    args,
                ));
                return true;
            }
            other => {}
        }
        return false;
    }

    fn should_gen(&self, r: &AstRoot) -> bool {
        for attr in &r.attrs {
            match &attr {
                Attr::Target(tgts) => {
                    if !tgts.contains(&self.flags.target) {
                        return false;
                    }
                }
                other => {}
            }
        }
        true
    }

    /// presaves idx but wont push into sbuf
    fn alloc_label(&mut self) -> String {
        let name = format!("label_{}", self.labels.len());
        self.labels.insert(name.clone(), self.sbuf.len());
        name
    }

    pub fn sizeof(ft: &FType) -> u64 {
        ft.size(None)
    } 


    fn gen_array_store(&mut self, el_type: &FType, idx_r: Option<AstRoot>, from: &FValue,
        to: &FValue) {
        let el_size = match &el_type {
            anyft if anyft.if_struct().is_some() => {
                let usemods = self.get_use_paths();
                let stnm = anyft.if_struct().unwrap();
                let struct_info = self.struct_tab.get(&stnm, &usemods)
                    .expect(&format!("Unknown struct type {}", stnm));
                struct_info.size as u64 
            },
            other => Self::sizeof(other)
        };

        if let Some(idx_rv) = idx_r {
            let el_idx_gd = self.gen_expr(idx_rv.node);

            let offset_tmp = self.new_temp(&FType::Ptr);

            self.fbuild.assign_instr(
                offset_tmp.clone(),
                FType::Ptr,
                FInstr::BinaryOp(
                    IRBinOp::Mul,
                    FValue::new(FVal::UConst(el_size), FType::Usize),
                    el_idx_gd.val.unwrap()
                )
            );

            self.fbuild.assign_instr(
                offset_tmp.clone(),
                FType::Ptr,
                FInstr::BinaryOp(
                    IRBinOp::Add,
                    offset_tmp.clone(),
                    from.clone()
                )
            );
        }

        if matches!(*el_type, FType::Struct(_)) {
            let args = vec![
                (to.clone(), FType::Ptr), // dst
                (from.clone(), FType::Ptr), // src 
                (FValue::new(
                    FVal::UConst(el_size),
                    FType::Usize
                ), FType::Usize) // size 
            ];

            self.fbuild.add_instr(FInstr::Call(
                "memcpy".into(),
                args,
            ));
        } else {
            self.fbuild.add_instr(
                FInstr::Store(
                    to.clone(),
                    from.clone(),
                    el_type.clone()
                ) 
            );
        }
    }

    /// Return struct size and max alignment 
    fn get_struct_size(&mut self, name: &str) -> (usize, usize) {
        let paths = self.get_use_paths();
        let struct_info = self.struct_tab.get(name, &paths)
            .expect(&format!("Unknown struct {}", name));
        (struct_info.size, struct_info.max_alignment)
    }
    
    fn gen_intrinsic(&mut self, intrin: Intrinsic, rightdat: GenData) 
            -> GenData {
        let mut resd = GenData::new();
        match intrin {
            Intrinsic::Len => {
                let tmp = self.new_temp(&FType::uint);
                resd.val = Some(tmp.clone());
                resd.ftype = FType::uint;

                match rightdat.ftype {
                    FType::strconst => {
                        self.fbuild.assign_instr(
                            tmp,
                            FType::uint,
                            FInstr::Call(
                                "strlen".into(), // libc
                                vec![(rightdat.val.unwrap(), FType::Ptr)],
                            )
                        );

                    }
                    FType::Array(_el, l) => {
                        if let Some(var) = &rightdat.var {
                            let len_name = format!("__va_len_{var}");
                            if self.fbuild.args_passed.iter().any(|a| a.name == len_name) {
                                resd.val = Some(FValue::new(FVal::VarTmp(len_name), FType::uint));
                                return resd;
                            }
                        }
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::uint,
                            FInstr::Copy(
                                FType::uint,
                                FValue::new(
                                    FVal::UConst(l as u64),
                                    FType::uint
                                )
                            )
                        );
                    }
                    FType::Slice(_el) => {
                        let len_addr = self.new_temp(&FType::Ptr);
                        self.fbuild.assign_instr(
                            len_addr.clone(),
                            FType::Ptr,
                            FInstr::GetAddr(
                                rightdat.val.unwrap(),
                                FValue::new(FVal::UConst(8), FType::uint),
                            ),
                        );
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::uint,
                            FInstr::Load(len_addr, FType::uint),
                        );
                    }
                    other => unimplemented!("{:#?}", other)
                }
            }
            Intrinsic::Sizeof => {
                let tmp = self.new_temp(&FType::uint);
                let s = match rightdat.ftype {
                    FType::Struct(st) => {
                        let paths = self.get_use_paths(); 
                        let struct_info = self.struct_tab.get(&st, &paths)
                            .expect(&format!(
                                    "Internal: can't get struct {}",
                                    st)
                            );
                        struct_info.size as u64 
                    }
                    FType::Generic(ref name, _) => {
                        let func_name = self.fbuild.func.as_ref().map(|f| f.name.clone()).unwrap_or_default();
                        let suffix = func_name.strip_suffix("_0").unwrap_or(&func_name);
                        let concrete = suffix.rsplit('_').next().unwrap_or(name);
                        match concrete {
                            "ubyte" | "ibyte" => 1,
                            "u32" | "i32" | "single" => 4,
                            "uint" | "int" | "double" => 8,
                            _ => 0,
                        }
                    }
                    ref _other => rightdat.ftype.size(Some(self.flags.target))
                };

                self.fbuild.assign_instr(
                    tmp.clone(),
                    FType::uint,
                    FInstr::Copy(
                        FType::uint,
                        FValue::new(FVal::UConst(s), FType::uint)
                    )
                );
                resd.val = Some(tmp);
                resd.ftype = FType::uint;
            }
            Intrinsic::Typeof => {
                resd.ftype = rightdat.ftype;
            }
            Intrinsic::BitsOf => {
                match rightdat.ftype {
                    FType::double => {
                        let tmp = self.new_temp(&FType::uint);
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::uint,
                            FInstr::ReinterpretBits(
                                rightdat.val.unwrap(),
                                rightdat.ftype.clone(),
                                FType::uint
                            )
                        );
                        resd.val = Some(tmp);
                        resd.ftype = FType::uint;
                    }
                    FType::single => {
                        let tmp = self.new_temp(&FType::u32);
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::u32,
                            FInstr::ReinterpretBits(
                                rightdat.val.unwrap(),
                                rightdat.ftype.clone(),
                                FType::u32
                            )
                        );
                        resd.val = Some(tmp);
                        resd.ftype = FType::u32;
                    }
                    other => panic!("Can't use _bits for type {}", other)
                }

            }
            Intrinsic::FromBits => {
                match rightdat.ftype {
                    FType::uint => {
                        let tmp = self.new_temp(&FType::double);
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::double,
                            FInstr::ReinterpretBits(
                                rightdat.val.unwrap(),
                                rightdat.ftype.clone(),
                                FType::double,
                            )
                        );
                        resd.ftype = FType::double;
                        resd.val = Some(tmp);
                    }
                    FType::u32 => {
                        let tmp = self.new_temp(&FType::single);
                        self.fbuild.assign_instr(
                            tmp.clone(),
                            FType::single,
                            FInstr::ReinterpretBits(
                                rightdat.val.unwrap(),
                                rightdat.ftype.clone(),
                                FType::single
                            )
                        );
                        resd.ftype = FType::single;
                        resd.val = Some(tmp);
                    }
                    other => panic!("Can't use _frombits for type {}", other)
                }

            }
        }
        resd
    }
}

fn specialize_method(
    node: &AstNode,
    template_name: &str,
    concrete_name: &str,
    substitutions: &HashMap<String, FType>,
) -> Option<AstNode> {
    match node {
        AstNode::Function { name, args, ret_type, body, public } => {
            let specialized_name = name.path_to_string()
                .replacen(template_name, concrete_name, 1);
            Some(AstNode::Function {
                name: Box::new(AstNode::string_to_path(&specialized_name)),
                args: args.iter().cloned().map(|mut arg| {
                    arg.ftype = specialize_method_ftype(
                        &substitute_ftype(&arg.ftype, substitutions),
                        template_name,
                        concrete_name,
                    );
                    arg
                }).collect(),
                ret_type: specialize_method_ftype(
                    &substitute_ftype(ret_type, substitutions),
                    template_name,
                    concrete_name,
                ),
                body: body.clone(),
                public: *public,
            })
        }
        AstNode::FunctionOverload { func, idx, public } => {
            specialize_method(func, template_name, concrete_name, substitutions)
                .map(|func| AstNode::FunctionOverload {
                    func: Box::new(func),
                    idx: *idx,
                    public: *public,
                })
        }
        _ => None,
    }
}

fn specialize_method_ftype(ft: &FType, template_name: &str, concrete_name: &str) -> FType {
    match ft {
        FType::Struct(name) if name == template_name
            => FType::Struct(concrete_name.to_owned()),
        FType::StructPtr(name) if name == template_name
            => FType::StructPtr(concrete_name.to_owned()),
        FType::StructHeapPtr(name) if name == template_name
            => FType::StructHeapPtr(concrete_name.to_owned()),
        FType::Array(el, count) => FType::Array(
            Box::new(specialize_method_ftype(el, template_name, concrete_name)),
            *count,
        ),
        other => other.clone(),
    }
}

fn contains_generic_ftype(ft: &FType) -> bool {
    match ft {
        FType::Generic(_, args) => args.is_empty() || args.iter().any(contains_generic_ftype),
        FType::Array(el, _) | FType::TypePtr(el) => contains_generic_ftype(el),
        _ => false,
    }
}

fn is_move_type(ft: &FType) -> bool {
    matches!(ft, FType::Struct(_) | FType::StructHeapPtr(_))
}

#[derive(Debug)] 
pub struct FuncBuilder {
    pub func: Option<FFunction>,
    pub ready: bool,
    pub args_passed: Vec<FuncArg>,
}

impl FuncBuilder {
    pub fn new() -> FuncBuilder {
        FuncBuilder { 
            func: None,
            ready: false,
            args_passed: Vec::new(),
        }
    }

    pub fn add_func(&mut self, f: FFunction, args: Vec<FuncArg>) {
        self.func = Some(f);
        self.args_passed = args;
    }

    pub fn add_instr(&mut self, i: FInstr) {
        if let Some(f) = self.func.as_mut() {
            f.add_instr(i);
        } else {
            panic!("Can't get function in fbuild!");
        }
    }

    pub fn assign_instr(&mut self, dst: FValue, t: FType, i: FInstr) {
        if let Some(f) = self.func.as_mut() {
            f.assign_instr(dst, t, i);
        } else {
            panic!("Can't get current function in fbuild!")
        }
    }

    pub fn pop_func(&mut self) -> Option<FFunction> {
        if !self.ready {
            return None;
        }

        let cl = match &self.func {
            Some(f) => f.clone(),
            None => {return None;}
        };
        self.func = None;
        Some(cl)
    }

    pub fn add_block<S>(&mut self, name: S) 
        where S: Into<String> {
        if let Some(f) = self.func.as_mut() {
            let blk = FBlock::new(name.into());
            let id = f.add_blk(blk);
            f.set_cur_blkid(id);
        } else {
            panic!("Can't get current func in fbuild!")
        }
    }

    pub fn add_term(&mut self, term: FTerm) {
        if let Some(f) = self.func.as_mut() {
            f.add_term(term);
        } else {
            panic!("Can't get current func in fbuild!")
        }
    }
}

/// code generation data for each generated expression
#[derive(Debug, Clone)]
pub struct GenData {
    pub var: Option<String>,
    pub ftype: FType,

    pub val: Option<FValue>,
    pub qtype: Option<FType>,
   
    pub instrs: Vec<FInstr>,

    pub returned: bool, // if expr has return 
    pub by_addr: bool,
}

impl GenData {
    pub fn new() -> GenData {
        GenData {
            var: None,
            ftype: FType::none,
            instrs: Vec::new(),
            val: None,
            qtype: None,
            returned: false,
            by_addr: false,
        }
    }
}

#[derive(Debug, Clone)]
pub struct FuncData {
    pub name: String,
    pub ret_type: FType,
}

impl FuncData {
    pub fn new(name: String, t: FType) -> 
    FuncData {
        FuncData {
            name: name,
            ret_type: t,
        }
    }
}

#[derive(Debug, Clone)]
pub struct FSymbTabData {
    pub scope: usize,
    pub name: String,
}

impl FSymbTabData {
    /// usize is scope, string is name
    pub fn new(scope: usize, name: String) -> FSymbTabData {
        FSymbTabData {
            scope: scope,
            name: name,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ArrayData {
    pub id: usize,     
    pub len: usize, 
    pub el_type: FType,
}

impl ArrayData {
    pub fn new(id: usize, len: usize, elt: FType) -> ArrayData {
        ArrayData {
            id: id,
            len: len,
            el_type: elt
        }
    }
}
