//! 候補スナップショット上書き（`SnapshotOverlay` は `archsig_ir::overlay` に統合）および `EvalResult` ラッパ。

use crate::error::{EvalError, EvalResult};
use archsig_ir::overlay as ir_overlay;
use archsig_ir::store::{HandleRef, LoadedHandle};
use archsig_ir::{IrResult, IrValue, WireJson};
use archsig_lang::error::LangExitKind;

pub use archsig_ir::overlay::{SnapshotOverlay, encode_ir_value, encode_opt_ir_value};

fn ir_err_to_eval(err: archsig_ir::IrError) -> EvalError {
    match err.exit {
        LangExitKind::Usage => EvalError::usage(err.message),
        _ => EvalError::invalid(err.message),
    }
}

/// 型付きハンドル `<handle>#<idx>` から `SnapshotOverlay` を抽出する。
pub fn extract_overlay_from_handle(
    loaded: &LoadedHandle,
    href: &HandleRef,
) -> EvalResult<SnapshotOverlay> {
    ir_overlay::extract_overlay_from_handle(loaded, href).map_err(ir_err_to_eval)
}

/// タグ付き `WireJson` から `Option<IrValue>` を厳密復元する (`"missing"` は `None`)。
pub fn decode_wire_opt_ir_value(v: &WireJson) -> EvalResult<Option<IrValue>> {
    ir_overlay::decode_wire_opt_ir_value(v).map_err(ir_err_to_eval)
}

/// タグ付き `WireJson` から `IrValue` を厳密復元する。
pub fn decode_wire_ir_value(v: &WireJson) -> EvalResult<IrValue> {
    ir_overlay::decode_wire_ir_value(v).map_err(ir_err_to_eval)
}

#[allow(dead_code)]
fn _keep_ir_result(_: IrResult<()>) {}
