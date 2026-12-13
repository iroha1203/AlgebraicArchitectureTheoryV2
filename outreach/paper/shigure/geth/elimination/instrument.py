"""Create an isolated comparison build of the archived ArchSig v0.6.0."""
import shutil
import subprocess
import sys
from pathlib import Path

src, dest = map(Path, sys.argv[1:])
shutil.copytree(src, dest, ignore=shutil.ignore_patterns("target", ".git", ".archsig"))
file = dest / "crates/compiler/src/solve/ariadne_solve.rs"
text = file.read_text()


def replace(old, new):
    global text
    if text.count(old) != 1:
        raise ValueError(old)
    text = text.replace(old, new)


# Both arms use the stock partitioner. Pool rows only AFTER the default
# eligibility checks, before elimination. One leaf needs no merge nodes.
replace("""    let patches = build_closed_patch_cover(ctx, prob, &mat, &rhs, &candidate_set, &var_names, zero);
    if patches.len() < 2 {
        return Ok(None);
    }""", """    let mut patches = build_closed_patch_cover(ctx, prob, &mat, &rhs, &candidate_set, &var_names, zero);
    if patches.len() < 2 {
        return Ok(None);
    }
    if std::env::var("PAPER_MODE").as_deref() == Ok("global") {
        let all = BTreeMap::from([("all".to_owned(), (0..mat.len()).collect())]);
        patches = materialize_patches(all, &mat, &rhs);
    }""")
replace("if prep.patches.len() < 2 || total_internal == 0", "if total_internal == 0")
replace("    for (patch, (x_vars, z_vars)) in prep.patches.iter().zip(parts) {",
        """    let mut rows = 0;
    for (patch, (x_vars, z_vars)) in prep.patches.iter().zip(parts) {
        let misses = stats.leaf_misses;""")
replace("        leaf_summaries.push(eliminate_leaf_cached(&ac, patch, x_vars, z_vars, stats)?);",
        """        leaf_summaries.push(eliminate_leaf_cached(&ac, patch, x_vars, z_vars, stats)?);
        if stats.leaf_misses > misses {
            rows += patch.equations.len();
        }""")
replace("    Ok(AriadneTreeResult {", """    eprintln!("paper {} {} {} {} {}", stats.leaf_hits, stats.leaf_misses,
              stats.merge_hits, stats.merge_misses, rows);
    Ok(AriadneTreeResult {""")
file.write_text(text)
subprocess.run(["cargo", "build", "--locked", "-j", "2", "--bin", "archsig"],
               cwd=dest, check=True, timeout=600)
