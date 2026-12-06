//! `archsig-input` → `archsig-shigure` 変換層の公開境界。
//!
//! 責務:
//! - 同一 Atom 定義の検証済み三入力束（`archsig_input::input::CheckedInputs`）から SHIGURE IR への明示的変換
//! - 結論注入禁止（残差 ideal・解・空性・参加変数数を外部入力として拒否）の型と検証による強制
//! - `Origin`（静的解析・実行観測・LLM 読解候補・人間採用）と参照位置・欠測スロットの完全な保持

mod lower;
mod lower_app_e;
mod lower_ch11;
mod lower_ch12;
mod lower_ch16;
mod lower_ch20;
mod lower_ch21;
mod lower_ch23;
mod lower_ch24;
mod lower_diagram;
mod lower_expr;
pub(crate) use lower_expr::resolve_archmap_origin_with_atom;
mod lower_family;
mod lower_morphism;
mod lower_observed;
pub(crate) use lower_observed::{
    ObservedLookup, archmap_value_to_scalar, bind_task_scalar_params, resolve_observed_coord_bound,
};
mod lower_path;
mod lower_phase3;
mod lower_phase4_diag_atlas;
mod lower_phase4_lift_artin;
mod lower_phase5_occ;
mod lower_phase5_partial;
mod lower_phase5_rev;
mod lower_transfer;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_app_e;
#[cfg(test)]
mod tests_ch11;
#[cfg(test)]
mod tests_ch12;
#[cfg(test)]
mod tests_ch16;
#[cfg(test)]
mod tests_ch20;
#[cfg(test)]
mod tests_ch21;
#[cfg(test)]
mod tests_ch23;
#[cfg(test)]
mod tests_ch24;
#[cfg(test)]
mod tests_extra;
#[cfg(test)]
mod tests_phase2;
#[cfg(test)]
mod tests_phase2_neg;
#[cfg(test)]
mod tests_phase3;
#[cfg(test)]
mod tests_phase3_neg;
#[cfg(test)]
mod tests_phase4;
#[cfg(test)]
mod tests_phase4_neg;
#[cfg(test)]
mod tests_phase5;
#[cfg(test)]
mod tests_phase5_neg;

use crate::ir::artin::CheckedArtinTask;
use crate::ir::atlas::CheckedAtlasTask;
use crate::ir::diagnostics::CheckedDiagnosticsTask;
use crate::ir::diagram::CheckedDiagramTask;
use crate::ir::hankel::CheckedHankelTask;
use crate::ir::int_obs::CheckedIntObsTask;
use crate::ir::lift::CheckedLiftTask;
use crate::ir::migration_plan::CheckedMigrationPlanTask;
use crate::ir::multi_lift::CheckedMultiLiftTask;
use crate::ir::multisource::CheckedMultisourceTask;
use crate::ir::observation::CheckedObservationTask;
use crate::ir::occurrence::CheckedOccurrenceTask;
use crate::ir::open_repair::CheckedOpenRepairTask;
use crate::ir::partial::CheckedPartialTask;
use crate::ir::path::CheckedPathTask;
use crate::ir::repair_obs::CheckedRepairObsTask;
use crate::ir::revision::CheckedRevisionTask;
use crate::ir::robustness::{CheckedChevalleyTask, CheckedRobustnessTask};
use crate::ir::safe_scheme::CheckedSafeSchemeTask;
use crate::ir::transfer::CheckedTransferTask;
use crate::ir::validate::{CheckedShigureTask, ValidationError};
use crate::ir::visibility::CheckedVisibilityTask;
use archsig_input::input::CheckedInputs;

/// 変換層の共通トレイト境界。
///
/// 既存の `CheckedInputs`（Atom 定義・Law・ArchMap の同一性を検証済みの不変束）を直接受け取り、
/// 異なる Atom 定義で検査された Law と ArchMap の混在を型レベルで防ぐ。
pub trait ToShigureTask {
    fn convert(&self, inputs: &CheckedInputs) -> Result<CheckedShigureTask, ValidationError>;
}

/// `CheckedInputs` から図式補完タスク `CheckedDiagramTask` への変換境界。
pub trait ToShigureDiagramTask {
    fn convert_diagram(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedDiagramTask, ValidationError>;
}

/// `CheckedInputs` から一段変更経路タスク `CheckedPathTask` への変換境界。
pub trait ToShigurePathTask {
    fn convert_path(&self, inputs: &CheckedInputs) -> Result<CheckedPathTask, ValidationError>;
}

/// `CheckedInputs` から合法状態移送タスク `CheckedTransferTask` への変換境界。
pub trait ToShigureTransferTask {
    fn convert_transfer(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedTransferTask, ValidationError>;
}

/// `CheckedInputs` から頑健判定タスク `CheckedRobustnessTask` への変換境界。
pub trait ToShigureRobustnessTask {
    fn convert_robustness(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedRobustnessTask, ValidationError>;
}

/// `CheckedInputs` から Chevalley 四分類タスク `CheckedChevalleyTask` への変換境界。
pub trait ToShigureChevalleyTask {
    fn convert_chevalley(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedChevalleyTask, ValidationError>;
}

/// `CheckedInputs` から追加観測タスク `CheckedObservationTask` への変換境界。
pub trait ToShigureObservationTask {
    fn convert_observation(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedObservationTask, ValidationError>;
}

/// `CheckedInputs` から全 syzygy 平方零 lift タスク `CheckedLiftTask` への変換境界。
pub trait ToShigureLiftTask {
    fn convert_lift(&self, inputs: &CheckedInputs) -> Result<CheckedLiftTask, ValidationError>;
}

/// `CheckedInputs` から Artin 試験タスク `CheckedArtinTask` への変換境界。
pub trait ToShigureArtinTask {
    fn convert_artin(&self, inputs: &CheckedInputs) -> Result<CheckedArtinTask, ValidationError>;
}

/// `CheckedInputs` から診断層・整数診断タスク `CheckedDiagnosticsTask` への変換境界。
pub trait ToShigureDiagnosticsTask {
    fn convert_diagnostics(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedDiagnosticsTask, ValidationError>;
}

/// `CheckedInputs` から有限グラフ実 adapter・Atlas 細分化タスク `CheckedAtlasTask` への変換境界。
pub trait ToShigureAtlasTask {
    fn convert_atlas(&self, inputs: &CheckedInputs) -> Result<CheckedAtlasTask, ValidationError>;
}

/// `CheckedInputs` から出現同定・使用文脈同値・補助属性タスク `CheckedOccurrenceTask` への変換境界。
pub trait ToShigureOccurrenceTask {
    fn convert_occurrence(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedOccurrenceTask, ValidationError>;
}

/// `CheckedInputs` から部分提示・欠測と開領域の確定評価タスク `CheckedPartialTask` への変換境界。
pub trait ToShigurePartialTask {
    fn convert_partial(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedPartialTask, ValidationError>;
}

/// `CheckedInputs` から観測改訂・無効化錐・SNF 再利用タスク `CheckedRevisionTask` への変換境界。
pub trait ToShigureRevisionTask {
    fn convert_revision(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedRevisionTask, ValidationError>;
}

/// `CheckedInputs` から多源衝突・検証後最小由来支持タスク `CheckedMultisourceTask` への変換境界。
pub trait ToShigureMultisourceTask {
    fn convert_multisource(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedMultisourceTask, ValidationError>;
}

/// `CheckedInputs` から第21章後半（適応的問い合わせ・三項保存則・整数十分性・上書き置換とパレート最適化）
/// タスク `CheckedRepairObsTask` への変換境界。
pub trait ToShigureRepairObsTask {
    fn convert_repair_obs(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedRepairObsTask, ValidationError>;
}

/// `CheckedInputs` から付録 E（段階移行の同時変更幅・一時接続資源・費用最適化・最適経路 groupoid）
/// タスク `CheckedMigrationPlanTask` への変換境界。
pub trait ToShigureMigrationPlanTask {
    fn convert_migration_plan(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedMigrationPlanTask, ValidationError>;
}

/// `CheckedInputs` から第20章後半（局所可視性・共有照合忠実性・最小公開補完）
/// タスク `CheckedVisibilityTask` への変換境界。
pub trait ToShigureVisibilityTask {
    fn convert_visibility(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedVisibilityTask, ValidationError>;
}

/// `CheckedInputs` から第24章（全域多項式操作の最大安全状態スキームと安定語長）
/// タスク `CheckedSafeSchemeTask` への変換境界。
pub trait ToShigureSafeSchemeTask {
    fn convert_safe_scheme(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedSafeSchemeTask, ValidationError>;
}

/// `CheckedInputs` から第12章後半（混合・三重持ち上げ障害・非可換重なり・将来要求耐性）
/// タスク `CheckedMultiLiftTask` への変換境界。
pub trait ToShigureMultiLiftTask {
    fn convert_multi_lift(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedMultiLiftTask, ValidationError>;
}

/// `CheckedInputs` から第11章 §11.12（閉部分観測からの不能証拠・境界固定内部置換）
/// タスク `CheckedOpenRepairTask` への変換境界。
pub trait ToShigureOpenRepairTask {
    fn convert_open_repair(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedOpenRepairTask, ValidationError>;
}

/// `CheckedInputs` から第23章 §23.4（有限ハンケル表からの最小線形実現復元・有界長同型比較）
/// タスク `CheckedHankelTask` への変換境界。
pub trait ToShigureHankelRealizationTask {
    fn convert_hankel_realization(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedHankelTask, ValidationError>;
}

/// `CheckedInputs` から第16章 §16.12・付録 C（整数障害の有限素数冪判定・零性反映・調和レギュレータ）
/// タスク `CheckedIntObsTask` への変換境界。
pub trait ToShigureIntObsTask {
    fn convert_integer_obstruction(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedIntObsTask, ValidationError>;
}

/// `@snapshot/subject` 形式の明示対象指定。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubjectTarget {
    pub snapshot: String,
    pub subject: String,
}

/// Observed `apply` の `Architecture` 経由などで注入する ArchMap 上書き値。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverrideValue {
    Scalar(crate::ir::term::ScalarLit),
    Text(String),
    Bool(bool),
}

/// CLI `bind` や先行問い（Observed / SHIGURE）から変換層へ渡す束縛集合。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShigureBindings {
    /// 座標名 / Entity 完全名 / 短名 -> `@snapshot/subject` 指定。
    pub subject_bindings: std::collections::BTreeMap<String, SubjectTarget>,
    /// 座標名 / field 完全名 / 短名 -> 注入するスカラー値。
    pub scalar_bindings: std::collections::BTreeMap<String, crate::ir::term::ScalarLit>,
    /// `(snapshot, subject, field_full)` -> Observed `apply` などからの ArchMap 上書き値。
    pub archmap_overrides: std::collections::BTreeMap<(String, String, String), OverrideValue>,
    /// スカラー束縛キー -> 依存元リクエスト ID（由来追跡用）。
    pub dep_origins: std::collections::BTreeMap<String, String>,
}

/// `CheckedInputs` から指定 SHIGURE タスクを抽出して `CheckedShigureTask` へ変換する標準変換器。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShigureConverter {
    /// 明示指定する `shigure task` 名（完全名 `Reading.Task` または一意な短名 `Task`）。
    /// `None` のときは Law 内の一意な `shigure task`、または task 未宣言かつ
    /// `(comparison, change_spec)` が一意に定まる場合のみ自動選択する。
    pub task_name: Option<String>,
    /// ArchMap の `observed` 座標参照で対象を絞る snapshot ID（省略時は全 snapshot で一意一致を要求）。
    pub snapshot_id: Option<String>,
    /// 複数 subject 明示指定や先行問いからの依存束縛。
    pub bindings: ShigureBindings,
}

impl ShigureConverter {
    pub fn for_task(task_name: impl Into<String>) -> Self {
        Self {
            task_name: Some(task_name.into()),
            snapshot_id: None,
            bindings: ShigureBindings::default(),
        }
    }

    pub fn with_snapshot(mut self, snapshot_id: impl Into<String>) -> Self {
        self.snapshot_id = Some(snapshot_id.into());
        self
    }

    pub fn with_bindings(mut self, bindings: ShigureBindings) -> Self {
        self.bindings = bindings;
        self
    }
}

impl ToShigureTask for ShigureConverter {
    fn convert(&self, inputs: &CheckedInputs) -> Result<CheckedShigureTask, ValidationError> {
        lower::convert_checked_inputs(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureDiagramTask for ShigureConverter {
    fn convert_diagram(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedDiagramTask, ValidationError> {
        lower_diagram::convert_diagram_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigurePathTask for ShigureConverter {
    fn convert_path(&self, inputs: &CheckedInputs) -> Result<CheckedPathTask, ValidationError> {
        lower_path::convert_path_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureTransferTask for ShigureConverter {
    fn convert_transfer(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedTransferTask, ValidationError> {
        lower_transfer::convert_transfer_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureRobustnessTask for ShigureConverter {
    fn convert_robustness(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedRobustnessTask, ValidationError> {
        lower_phase3::convert_robustness_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureChevalleyTask for ShigureConverter {
    fn convert_chevalley(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedChevalleyTask, ValidationError> {
        lower_phase3::convert_chevalley_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureObservationTask for ShigureConverter {
    fn convert_observation(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedObservationTask, ValidationError> {
        lower_phase3::convert_observation_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureLiftTask for ShigureConverter {
    fn convert_lift(&self, inputs: &CheckedInputs) -> Result<CheckedLiftTask, ValidationError> {
        lower_phase4_lift_artin::convert_lift_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureArtinTask for ShigureConverter {
    fn convert_artin(&self, inputs: &CheckedInputs) -> Result<CheckedArtinTask, ValidationError> {
        lower_phase4_lift_artin::convert_artin_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureDiagnosticsTask for ShigureConverter {
    fn convert_diagnostics(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedDiagnosticsTask, ValidationError> {
        lower_phase4_diag_atlas::convert_diagnostics_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureAtlasTask for ShigureConverter {
    fn convert_atlas(&self, inputs: &CheckedInputs) -> Result<CheckedAtlasTask, ValidationError> {
        lower_phase4_diag_atlas::convert_atlas_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureOccurrenceTask for ShigureConverter {
    fn convert_occurrence(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedOccurrenceTask, ValidationError> {
        lower_phase5_occ::convert_occurrence_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigurePartialTask for ShigureConverter {
    fn convert_partial(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedPartialTask, ValidationError> {
        lower_phase5_partial::convert_partial_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureRevisionTask for ShigureConverter {
    fn convert_revision(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedRevisionTask, ValidationError> {
        lower_phase5_rev::convert_revision_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureMultisourceTask for ShigureConverter {
    fn convert_multisource(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedMultisourceTask, ValidationError> {
        lower_phase5_rev::convert_multisource_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureRepairObsTask for ShigureConverter {
    fn convert_repair_obs(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedRepairObsTask, ValidationError> {
        lower_ch21::convert_repair_obs_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureMigrationPlanTask for ShigureConverter {
    fn convert_migration_plan(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedMigrationPlanTask, ValidationError> {
        lower_app_e::convert_migration_plan_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureVisibilityTask for ShigureConverter {
    fn convert_visibility(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedVisibilityTask, ValidationError> {
        lower_ch20::convert_visibility_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureSafeSchemeTask for ShigureConverter {
    fn convert_safe_scheme(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedSafeSchemeTask, ValidationError> {
        lower_ch24::convert_safe_scheme_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureMultiLiftTask for ShigureConverter {
    fn convert_multi_lift(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedMultiLiftTask, ValidationError> {
        lower_ch12::convert_multi_lift_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureOpenRepairTask for ShigureConverter {
    fn convert_open_repair(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedOpenRepairTask, ValidationError> {
        lower_ch11::convert_open_repair_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureHankelRealizationTask for ShigureConverter {
    fn convert_hankel_realization(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedHankelTask, ValidationError> {
        lower_ch23::convert_hankel_realization_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

impl ToShigureIntObsTask for ShigureConverter {
    fn convert_integer_obstruction(
        &self,
        inputs: &CheckedInputs,
    ) -> Result<CheckedIntObsTask, ValidationError> {
        lower_ch16::convert_integer_obstruction_task(
            inputs,
            self.task_name.as_deref(),
            self.snapshot_id.as_deref(),
            &self.bindings,
        )
    }
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure family` の完全名一覧を返す。
pub fn list_shigure_families(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().families.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure robustness` の完全名一覧を返す。
pub fn list_shigure_robustness_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .robustness_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure chevalley` の完全名一覧を返す。
pub fn list_shigure_chevalley_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .chevalley_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure observations` の完全名一覧を返す。
pub fn list_shigure_observation_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .observation_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure task` の完全名一覧を返す。
pub fn list_shigure_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().tasks.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure diagram` の完全名一覧を返す。
pub fn list_shigure_diagrams(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().diagrams.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure path` の完全名一覧を返す。
pub fn list_shigure_paths(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().paths.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure transfer` の完全名一覧を返す。
pub fn list_shigure_transfers(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().transfers.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure lift` の完全名一覧を返す。
pub fn list_shigure_lift_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().lift_tasks.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure artin` の完全名一覧を返す。
pub fn list_shigure_artin_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().artin_tasks.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure diagnostics` の完全名一覧を返す。
pub fn list_shigure_diagnostics_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .diagnostics_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure atlas` の完全名一覧を返す。
pub fn list_shigure_atlas_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs.law().shigure().atlas_tasks.keys().cloned().collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure occurrence` の完全名一覧を返す。
pub fn list_shigure_occurrence_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .occurrence_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure partial` の完全名一覧を返す。
pub fn list_shigure_partial_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .partial_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure revision` の完全名一覧を返す。
pub fn list_shigure_revision_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .revision_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure multisource` の完全名一覧を返す。
pub fn list_shigure_multisource_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .multisource_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure repair_obs` の完全名一覧を返す。
pub fn list_shigure_repair_obs_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .repair_obs_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure migration_plan` の完全名一覧を返す。
pub fn list_shigure_migration_plan_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .migration_plan_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure visibility` の完全名一覧を返す。
pub fn list_shigure_visibility_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .visibility_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure safe_scheme` の完全名一覧を返す。
pub fn list_shigure_safe_scheme_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .safe_scheme_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure multi_lift` の完全名一覧を返す。
pub fn list_shigure_multi_lift_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .multi_lift_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure open_repair` の完全名一覧を返す。
pub fn list_shigure_open_repair_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .open_repair_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure hankel_realization` の完全名一覧を返す。
pub fn list_shigure_hankel_realization_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .hankel_realization_tasks
        .keys()
        .cloned()
        .collect()
}

/// `CheckedInputs` 内の Law に宣言されている全 `shigure integer_obstruction` の完全名一覧を返す。
pub fn list_shigure_integer_obstruction_tasks(inputs: &CheckedInputs) -> Vec<String> {
    inputs
        .law()
        .shigure()
        .integer_obstruction_tasks
        .keys()
        .cloned()
        .collect()
}
