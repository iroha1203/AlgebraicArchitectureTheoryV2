//! 観測・読解・採用の由来種別（`OriginKind`）の共通定義。

/// 観測・読解・採用の由来種別。
/// LLM の読解候補・静的解析・実行観測・人間採用を型で区別し混同を防ぐ。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OriginKind {
    /// 静的解析による観測事実。
    StaticAnalysis,
    /// 実行観測による事実。
    RuntimeObservation,
    /// LLM による読解候補（確定事実ではない）。
    LlmCandidate,
    /// 人間が採用・確認した宣言または事実。
    HumanAdopted,
}

impl OriginKind {
    /// 文字列表現を返す。
    pub fn as_str(self) -> &'static str {
        match self {
            OriginKind::StaticAnalysis => "static_analysis",
            OriginKind::RuntimeObservation => "runtime_observation",
            OriginKind::LlmCandidate => "llm_candidate",
            OriginKind::HumanAdopted => "human_adopted",
        }
    }

    /// 文字列から由来種別をパースする。
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "static_analysis" => Some(OriginKind::StaticAnalysis),
            "runtime_observation" => Some(OriginKind::RuntimeObservation),
            "llm_candidate" => Some(OriginKind::LlmCandidate),
            "human_adopted" => Some(OriginKind::HumanAdopted),
            _ => None,
        }
    }

    /// wire 表現（`as_str` の別名）を返す。
    pub fn wire(self) -> &'static str {
        self.as_str()
    }

    /// wire 表現から由来種別をパースする（`parse` の別名）。
    pub fn from_wire(s: &str) -> Option<Self> {
        Self::parse(s)
    }
}
