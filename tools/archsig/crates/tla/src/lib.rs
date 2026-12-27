//! `archsig-tla`: 統一 IR ⇔ TLA+（TLC）言語非依存双方向連携ハブ（`archsig_tla_bridge.md`）。

pub mod export;
mod export_lower;
mod export_realization;
pub mod expr;
pub mod ident;
pub mod ingest;
mod ingest_map;
pub mod mapping;
pub mod render;
pub mod tlc_log;

pub const TLA_MAPPING_FORMAT: &str = "archsig.tla-mapping/1";

pub use archsig_common::fs::OutDirOptions as TlaOutOptions;
pub use export::{TlaExportCtx, TlaExportRequest, run_tla_export};
pub use ingest::{TlaIngestCliRequest, TlaIngestRequest, run_tla_ingest, run_tla_ingest_cli};
pub use render::{FairnessMode, IntBound};
pub use tlc_log::{ParsedTlcLog, TlcOutcomeKind, parse_tlc_log, parse_tlc_log_ext};
