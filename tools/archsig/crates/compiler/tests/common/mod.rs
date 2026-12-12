use archsig_common::control::Control;
#[allow(unused_imports)]
pub use archsig_common::test_support::TempDir;
use archsig_compiler::CompileCtx;
use archsig_ir::{EvidenceDoc, SourceFreshness, UnifiedIr, WireJsonExt};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::path::Path;

#[allow(dead_code)]
pub fn test_ctx<'a>(ir: &'a UnifiedIr, control: &'a Control) -> CompileCtx<'a> {
    test_ctx_with_state(ir, None, control)
}

#[allow(dead_code)]
pub fn test_ctx_with_state<'a>(
    ir: &'a UnifiedIr,
    state_dir: Option<&'a Path>,
    control: &'a Control,
) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir,
        control,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    }
}

#[allow(dead_code)]
pub fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    compile_multi_schemas(&[("a.atoms", schema)], &[("a.law", law)], map)
}

#[allow(dead_code)]
pub fn compile_multi(schema: &str, laws: &[(&str, &str)], map: &str) -> UnifiedIr {
    compile_multi_schemas(&[("a.atoms", schema)], laws, map)
}

#[allow(dead_code)]
pub fn compile_multi_schemas(
    schemas: &[(&str, &str)],
    laws: &[(&str, &str)],
    map: &str,
) -> UnifiedIr {
    let schema_list: Vec<String> = schemas.iter().map(|(n, _)| format!("\"{n}\"")).collect();
    let law_list: Vec<String> = laws.iter().map(|(n, _)| format!("\"{n}\"")).collect();
    let ws = format!(
        "workspace T {{\n  root \".\";\n  schemas [{}];\n  laws [{}];\n  maps [\"a.archmap\"];\n}}\n",
        schema_list.join(", "),
        law_list.join(", ")
    );
    let mut files = Vec::with_capacity(2 + schemas.len() + laws.len());
    let f_ws = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    files.push(f_ws.clone());
    let mut next_id = 1usize;
    let mut parsed_schemas = Vec::with_capacity(schemas.len());
    for (name, body) in schemas {
        let sf = SourceFile::new(next_id, (*name).to_owned(), (*body).to_owned());
        next_id += 1;
        parsed_schemas.push(parse_schema_file(&sf).unwrap());
        files.push(sf);
    }
    let mut parsed_laws = Vec::with_capacity(laws.len());
    for (name, body) in laws {
        let sf = SourceFile::new(next_id, (*name).to_owned(), (*body).to_owned());
        next_id += 1;
        parsed_laws.push(parse_law_file(&sf).unwrap());
        files.push(sf);
    }
    let f_map = SourceFile::new(next_id, "a.archmap".to_owned(), map.to_owned());
    let parsed_map = parse_archmap_file(&f_map).unwrap();
    files.push(f_map);
    let parsed_ws = parse_workspace_file(&f_ws).unwrap();
    let checked = check_bundle(
        files,
        &parsed_ws,
        &parsed_schemas,
        &parsed_laws,
        &[parsed_map],
        None,
    )
    .unwrap();
    archsig_ir::lower_bundle(&checked, None).unwrap()
}

#[allow(dead_code)]
pub fn cone_strs(ev: &EvidenceDoc) -> Vec<String> {
    let rev = ev.certificates["revision"].as_obj("revision").unwrap();
    rev.get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str("cone_item").ok().map(str::to_owned))
        .collect()
}

#[allow(dead_code)]
pub fn mus_sets(ev: &EvidenceDoc) -> Vec<Vec<String>> {
    let ms = ev.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    ms.get("minimal_conflict_sets")
        .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
        .unwrap()
        .iter()
        .map(|s| {
            s.as_arr("set")
                .unwrap()
                .iter()
                .filter_map(|x| x.as_str("sid").ok().map(str::to_owned))
                .collect()
        })
        .collect()
}
