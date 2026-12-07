use archsig_ir::UnifiedIr;
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;

pub fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
        .to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let parsed_ws = parse_workspace_file(&f0).unwrap();
    let parsed_s = parse_schema_file(&f1).unwrap();
    let parsed_l = parse_law_file(&f2).unwrap();
    let parsed_m = parse_archmap_file(&f3).unwrap();
    let checked = check_bundle(
        vec![f0, f1, f2, f3],
        &parsed_ws,
        &[parsed_s],
        &[parsed_l],
        &[parsed_m],
        None,
    )
    .unwrap();
    archsig_ir::lower_bundle(&checked, None).unwrap()
}

#[allow(dead_code)]
pub fn cone_strs(ev: &archsig_ir::EvidenceDoc) -> Vec<String> {
    let rev = ev.certificates["revision"].as_obj("revision").unwrap();
    rev.get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str("cone_item").ok().map(str::to_owned))
        .collect()
}

#[allow(dead_code)]
pub fn mus_sets(ev: &archsig_ir::EvidenceDoc) -> Vec<Vec<String>> {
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
