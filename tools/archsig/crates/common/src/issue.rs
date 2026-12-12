//! 入力・シリアライズ診断用の最小 Issue 型。

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Code {
    Syntax,
    DuplicateKey,
}

/// JSON 構文エラーおよびシリアライズ失敗の位置（JSON Pointer とバイト区間）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Location {
    ArchMap {
        pointer: String,
        span: Option<(usize, usize)>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Details {
    Empty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Issue {
    pub code: Code,
    pub message: String,
    pub location: Location,
    pub details: Details,
}
