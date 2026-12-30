//! IR 宣言解決・`--law-module` 検証・`--from-diff` ハンドル検証の共通ヘルパ。

use crate::shigure_bridge::eval_err_to_ir;
use archsig_ir::{IrError, IrResult, UnifiedIr, WireJsonExt};
use std::collections::BTreeSet;
use std::path::Path;

/// 指定された `--law-module <MOD>` が統一 IR 内に実在する Law モジュールであることを検証する（PRD C7）。
pub(crate) fn validate_law_module_exists(ir: &UnifiedIr, module: &str) -> IrResult<()> {
    let exists = ir
        .constraint_system
        .invariants
        .values()
        .any(|d| d.module == module)
        || ir
            .operation_system
            .operations
            .values()
            .any(|d| d.module == module)
        || ir.change_model.changes.values().any(|d| d.module == module)
        || ir
            .visibility_cover
            .views
            .values()
            .any(|d| d.module == module)
        || ir
            .visibility_cover
            .exposes
            .values()
            .any(|d| d.module == module)
        || ir
            .correspondence_model
            .correspondences
            .values()
            .any(|d| d.module == module)
        || ir
            .correspondence_model
            .migrations
            .values()
            .any(|d| d.module == module);
    if !exists {
        return Err(IrError::usage(
            "unknown_law_module",
            format!("unknown law module `{module}`"),
        ));
    }
    Ok(())
}

/// `--law-module <MOD>` 指定時の対象 `invariant` 群を解決・検証する（未指定時は同モジュールの `required` のみ）。
pub(crate) fn resolve_law_module_targets(
    ir: &UnifiedIr,
    law_module: &str,
    explicit_targets: &[String],
) -> IrResult<Vec<String>> {
    if explicit_targets.is_empty() {
        return Ok(ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.role == archsig_ir::InvariantRole::Required && i.module == law_module)
            .map(|i| i.qname.clone())
            .collect());
    }
    let mut out = Vec::with_capacity(explicit_targets.len());
    let mut seen = BTreeSet::new();
    for raw in explicit_targets {
        let inv = if !raw.contains('.') {
            let qualified = format!("{law_module}.{raw}");
            if let Some(found) = ir.constraint_system.invariants.get(&qualified) {
                found
            } else {
                archsig_eval::resolve_invariant(ir, raw).map_err(eval_err_to_ir)?
            }
        } else {
            archsig_eval::resolve_invariant(ir, raw).map_err(eval_err_to_ir)?
        };
        if inv.module != law_module {
            return Err(IrError::usage(
                "target_law_module_mismatch",
                format!(
                    "target invariant `{}` belongs to law module `{}`, not `{law_module}`",
                    inv.qname, inv.module
                ),
            ));
        }
        if seen.insert(inv.qname.clone()) {
            out.push(inv.qname.clone());
        }
    }
    Ok(out)
}

/// `diff --impact` ハンドルから検証済みで抽出した影響範囲データ（`verify --from-diff` / `plan-obs --test-cases --from-diff` 共通ゲート）。
pub(crate) struct LoadedDiffImpact {
    pub handle: String,
    pub affected_law_decls: BTreeSet<String>,
    pub unmodeled_paths: Vec<String>,
    pub matched_anchors: Vec<String>,
}

/// `--from-diff <diff-handle>` を検証し、`invalidation_cone` の必須フィールドを厳格抽出する。
/// `wrong_kind_is_usage` が `true` の場合は非 `diff --impact` ハンドルを `usage`（exit 64）、
/// `false` の場合は `invalid`（exit 65）として返す。
pub(crate) fn load_and_validate_diff_handle(
    state_dir: &Path,
    raw_diff_href: &str,
    live_ir_digest: &str,
    wrong_kind_is_usage: bool,
) -> IrResult<LoadedDiffImpact> {
    let href = archsig_ir::HandleRef::parse(raw_diff_href)?;
    if href.candidate_index.is_some() {
        return Err(IrError::usage(
            "invalid_diff_handle",
            format!("`--from-diff` expects a diff handle without `#idx`, got `{raw_diff_href}`"),
        ));
    }
    let (stored, cone_opt, _) = archsig_ir::store::load_handle_certificate_fields_verified(
        state_dir,
        &href.handle,
        "invalidation_cone",
        &["affected_law_decls", "unmodeled_paths", "matched_anchors"],
    )?;
    let make_kind_err = |msg: String| {
        if wrong_kind_is_usage {
            IrError::usage("invalid_diff_handle", msg)
        } else {
            IrError::invalid("invalid_diff_handle", msg)
        }
    };
    if stored.command != "diff" {
        return Err(make_kind_err(format!(
            "`--from-diff` handle `{}` came from `{}`, expected `diff --impact`",
            stored.handle, stored.command
        )));
    }
    if stored.ir_digest != live_ir_digest {
        return Err(IrError::invalid(
            "stale_diff_handle",
            format!(
                "diff handle `{}` was computed on ir_digest `{}` which does not match current workspace ir_digest `{live_ir_digest}`; re-run `archsig diff --impact` first",
                stored.handle, stored.ir_digest
            ),
        ));
    }
    let Some(cone_val) = cone_opt.as_ref() else {
        return Err(make_kind_err(format!(
            "diff handle `{}` does not contain `invalidation_cone` (must be produced by `archsig diff --impact`)",
            stored.handle
        )));
    };
    let cone = cone_val.as_obj("diff.invalidation_cone")?;
    let affected_raw = cone
        .get("affected_law_decls")
        .ok_or_else(|| {
            IrError::invalid(
                "invalid_diff_handle",
                format!(
                    "diff handle `{}` is missing `invalidation_cone.affected_law_decls`",
                    stored.handle
                ),
            )
        })?
        .as_arr("diff.affected_law_decls")?;
    let mut affected_law_decls = BTreeSet::new();
    for item in affected_raw {
        affected_law_decls.insert(item.as_str("diff.affected_law_decls[]")?.to_owned());
    }
    let mut unmodeled_paths = Vec::new();
    if let Some(up_raw) = cone.get("unmodeled_paths") {
        for item in up_raw.as_arr("diff.unmodeled_paths")? {
            unmodeled_paths.push(item.as_str("diff.unmodeled_paths[]")?.to_owned());
        }
    }
    let mut matched_anchors = Vec::new();
    if let Some(ma_raw) = cone.get("matched_anchors") {
        for item in ma_raw.as_arr("diff.matched_anchors")? {
            matched_anchors.push(item.as_str("diff.matched_anchors[]")?.to_owned());
        }
    }
    Ok(LoadedDiffImpact {
        handle: stored.handle,
        affected_law_decls,
        unmodeled_paths,
        matched_anchors,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn load_and_validate_diff_handle_rejects_candidate_index_suffix() {
        let err = load_and_validate_diff_handle(
            Path::new("/nonexistent"),
            "h_dif_0123456789ab#0",
            "sha256:0000",
            false,
        )
        .err()
        .expect("diff handle with #idx must be rejected");
        assert_eq!(err.code, "invalid_diff_handle");
    }
}
