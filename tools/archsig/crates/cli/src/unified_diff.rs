//! Unified Diff（`git diff -U0` / 標準 `git diff` / plain `diff -u`）の行ハンクパーサ（#8589）。
//!
//! 言語パーサを本体へ持ち込まず、純粋な Unified Diff テキストから変更ファイルおよび
//! 旧・新両座標系の変更行範囲（`path:L1-L2` / `path:file`）を抽出する。

use archsig_ir::{IrError, IrResult};
use std::collections::{BTreeMap, BTreeSet};

fn normalize_plain_diff_path(raw: &str) -> Option<String> {
    let before_tab = raw.split('\t').next().unwrap_or(raw).trim();
    if before_tab.is_empty() || before_tab == "/dev/null" {
        return None;
    }
    let unquoted =
        if before_tab.len() >= 2 && before_tab.starts_with('"') && before_tab.ends_with('"') {
            &before_tab[1..before_tab.len() - 1]
        } else {
            before_tab
        };
    let stripped = unquoted.trim_start_matches("./");
    if stripped.is_empty() {
        None
    } else {
        Some(stripped.replace('\\', "/"))
    }
}

fn normalize_diff_header_path(raw: &str, strip_prefix: &str) -> Option<String> {
    let before_tab = raw.split('\t').next().unwrap_or(raw).trim();
    if before_tab.is_empty() || before_tab == "/dev/null" {
        return None;
    }
    let unquoted =
        if before_tab.len() >= 2 && before_tab.starts_with('"') && before_tab.ends_with('"') {
            &before_tab[1..before_tab.len() - 1]
        } else {
            before_tab
        };
    let stripped = unquoted
        .strip_prefix(strip_prefix)
        .unwrap_or(unquoted)
        .trim_start_matches("./");
    if stripped.is_empty() {
        None
    } else {
        Some(stripped.replace('\\', "/"))
    }
}

/// `diff --git a/<old> b/<new>` 行から旧・新パスを抽出する（クォート形式・空白を含む非クォートパスにも対応）。
fn parse_diff_git_header_paths(rest: &str) -> (Option<String>, Option<String>) {
    let trimmed = rest.trim();
    if trimmed.is_empty() {
        return (None, None);
    }
    if trimmed.contains('"') {
        let mut tokens: Vec<&str> = Vec::new();
        let bytes = trimmed.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= bytes.len() {
                break;
            }
            if bytes[i] == b'"' {
                let start = i;
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == b'"' {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                tokens.push(&trimmed[start..i]);
            } else {
                let start = i;
                while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                tokens.push(&trimmed[start..i]);
            }
        }
        if tokens.len() >= 2 {
            return (
                normalize_diff_header_path(tokens[0], "a/"),
                normalize_diff_header_path(tokens[1], "b/"),
            );
        }
        return (None, None);
    }
    // 非クォート形式: `git diff` は空白を含むパスをクォートしないため `" b/"` 境界で分割する（R4 Minor-5）。
    // まず同一パス対称（`a/<p> b/<p>`）を優先検出し、非対称（リネーム等）は最後の `" b/"` 境界で分割する。
    if let Some(after_a) = trimmed.strip_prefix("a/") {
        for (pos, _) in after_a.match_indices(" b/") {
            let lhs = &after_a[..pos];
            let rhs = &after_a[pos + 3..];
            if lhs == rhs && !lhs.is_empty() {
                let p = normalize_plain_diff_path(lhs);
                return (p.clone(), p);
            }
        }
        if let Some((lhs, rhs)) = after_a.rsplit_once(" b/") {
            return (
                normalize_plain_diff_path(lhs),
                normalize_plain_diff_path(rhs),
            );
        }
    }
    let mut parts = trimmed.split_whitespace();
    if let (Some(a), Some(b)) = (parts.next(), parts.next()) {
        (
            normalize_diff_header_path(a, "a/"),
            normalize_diff_header_path(b, "b/"),
        )
    } else {
        (None, None)
    }
}

/// `Binary files a/<old> and b/<new> differ` から旧・新パスを抽出する。
fn parse_binary_files_differ_line(line: &str) -> Option<(Option<String>, Option<String>)> {
    let rest = line.strip_prefix("Binary files ")?;
    let body = rest.strip_suffix(" differ")?;
    let (lhs, rhs) = body.split_once(" and ")?;
    Some((
        normalize_diff_header_path(lhs, "a/"),
        normalize_diff_header_path(rhs, "b/"),
    ))
}

fn parse_hunk_range_pair(tok: &str, prefix: char) -> Option<(u32, u32)> {
    let rest = tok.strip_prefix(prefix)?;
    if let Some((s, c)) = rest.split_once(',') {
        let start = s.parse::<u32>().ok()?;
        let count = c.parse::<u32>().ok()?;
        Some((start, count))
    } else {
        let start = rest.parse::<u32>().ok()?;
        Some((start, 1))
    }
}

fn parse_unified_hunk_header(line: &str) -> Option<(u32, u32, u32, u32)> {
    let inner = line.strip_prefix("@@ ")?;
    let end_idx = inner.find(" @@")?;
    let mut parts = inner[..end_idx].split_whitespace();
    let old_tok = parts.next()?;
    let new_tok = parts.next()?;
    let (old_start, old_count) = parse_hunk_range_pair(old_tok, '-')?;
    let (new_start, new_count) = parse_hunk_range_pair(new_tok, '+')?;
    Some((old_start, old_count, new_start, new_count))
}

fn push_coalesced_line_ranges(entry: &mut Vec<(u32, u32)>, lines: &mut Vec<u32>) {
    if lines.is_empty() {
        return;
    }
    lines.sort_unstable();
    lines.dedup();
    let mut start = lines[0];
    let mut prev = start;
    for &ln in &lines[1..] {
        if ln <= prev.saturating_add(1) {
            prev = ln;
        } else {
            entry.push((start, prev));
            start = ln;
            prev = ln;
        }
    }
    entry.push((start, prev));
    lines.clear();
}

struct HunkState {
    header: (u32, u32, u32, u32),
    old_rem: u32,
    new_rem: u32,
    old_line: u32,
    new_line: u32,
    saw_body: bool,
    in_replace_block: bool,
    old_body_lines: Vec<u32>,
    new_body_lines: Vec<u32>,
}

impl HunkState {
    fn new(header: (u32, u32, u32, u32)) -> Self {
        let (os, oc, ns, nc) = header;
        Self {
            header,
            old_rem: oc,
            new_rem: nc,
            old_line: os.max(1),
            new_line: ns.max(1),
            saw_body: false,
            in_replace_block: false,
            old_body_lines: Vec::new(),
            new_body_lines: Vec::new(),
        }
    }

    fn flush(
        mut self,
        per_file: &mut BTreeMap<String, Vec<(u32, u32)>>,
        path: &str,
    ) -> IrResult<()> {
        if self.old_rem > 0 || self.new_rem > 0 {
            return Err(IrError::invalid(
                "invalid_unified_diff",
                format!(
                    "truncated unified diff hunk for `{path}` ({} old line(s), {} new line(s) missing)",
                    self.old_rem, self.new_rem
                ),
            ));
        }
        // 削除ファイル (`+++ /dev/null`) 等で出力パスが空の場合は切断検査のみ行い幽霊アンカー `":L1-L2"` を作らない（R4 Major-1）。
        if path.is_empty() {
            return Ok(());
        }
        let (old_start, old_count, new_start, new_count) = self.header;
        let entry = per_file.entry(path.to_owned()).or_default();
        if self.saw_body && (!self.old_body_lines.is_empty() || !self.new_body_lines.is_empty()) {
            // 旧ファイル座標（変更前ロック済みアンカー照合用）と新ファイル座標（relocate 済みアンカー照合用）を
            // 別々に範囲集約し、シフト隙間を跨ぐ過剰拡張なしに偽陰性を防ぐ（#8589）。
            push_coalesced_line_ranges(entry, &mut self.old_body_lines);
            push_coalesced_line_ranges(entry, &mut self.new_body_lines);
            return Ok(());
        }
        if new_count > 0 {
            let s = new_start.max(1);
            let e = s.saturating_add(new_count.saturating_sub(1));
            entry.push((s, e));
        }
        if old_count > 0 {
            let s = old_start.max(1);
            let e = s.saturating_add(old_count.saturating_sub(1));
            entry.push((s, e));
        }
        if new_count == 0 && old_count == 0 {
            let s = new_start.max(old_start).max(1);
            entry.push((s, s));
        }
        Ok(())
    }
}

/// Unified Diff テキストを解析し、重複統合済みの変更アンカー一覧（`path:file` / `path:L1-L2`）を返す。
pub(crate) fn parse_unified_diff_anchors(text: &str) -> IrResult<Vec<String>> {
    if text.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut per_file: BTreeMap<String, Vec<(u32, u32)>> = BTreeMap::new();
    let mut whole_files: BTreeSet<String> = BTreeSet::new();
    let mut git_old_path: Option<String> = None;
    let mut git_new_path: Option<String> = None;
    let mut cur_old_path: Option<String> = None;
    let mut cur_new_path: Option<String> = None;
    let mut cur_hunk: Option<HunkState> = None;
    let mut saw_any_change = false;
    let mut saw_minus_header = false;
    let mut saw_plus_header = false;
    let mut cur_file_had_hunk = false;
    let mut cur_git_had_meta_change = false;
    let mut in_git_binary_patch = false;

    let finalize_prev_file = |cur_hunk: &mut Option<HunkState>,
                              cur_old_path: &Option<String>,
                              cur_new_path: &Option<String>,
                              per_file: &mut BTreeMap<String, Vec<(u32, u32)>>,
                              whole_files: &mut BTreeSet<String>,
                              saw_minus_header: bool,
                              saw_plus_header: bool,
                              cur_file_had_hunk: bool,
                              cur_git_had_meta_change: bool,
                              git_old_path: &Option<String>,
                              git_new_path: &Option<String>,
                              saw_any_change: &mut bool|
     -> IrResult<()> {
        if let Some(hunk) = cur_hunk.take() {
            let path = cur_new_path
                .as_deref()
                .or(cur_old_path.as_deref())
                .unwrap_or("");
            hunk.flush(per_file, path)?;
        }
        if saw_minus_header && !saw_plus_header {
            return Err(IrError::invalid(
                "invalid_unified_diff",
                "unified diff file entry has `---` without matching `+++` header",
            ));
        }
        if saw_plus_header && !cur_file_had_hunk && cur_new_path.is_some() {
            return Err(IrError::invalid(
                "invalid_unified_diff",
                "unified diff file entry is missing `@@` hunk headers",
            ));
        }
        // テキストハンクのない正当な `git diff` メタデータ変更（空ファイル作成/削除・mode 変更のみ）を記録する
        if !saw_plus_header && !cur_file_had_hunk && cur_git_had_meta_change {
            if let Some(p) = git_old_path {
                whole_files.insert(p.clone());
                *saw_any_change = true;
            }
            if let Some(p) = git_new_path {
                whole_files.insert(p.clone());
                *saw_any_change = true;
            }
        }
        Ok(())
    };

    for raw_line in text.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        // アクティブなハンクの残り行（old_rem / new_rem）がある間は、`--- ` / `+++ ` / `diff --git ` で
        // 始まる削除・追加・文脈行もヘッダ誤認せず必ずハンク本文として消費する。
        if let Some(hunk) = cur_hunk.as_mut()
            && (hunk.old_rem > 0 || hunk.new_rem > 0)
        {
            if let Some(first) = line.bytes().next() {
                match first {
                    b' ' => {
                        if hunk.old_rem == 0 || hunk.new_rem == 0 {
                            return Err(IrError::invalid(
                                "invalid_unified_diff",
                                "unexpected context line exceeding hunk line counts",
                            ));
                        }
                        hunk.saw_body = true;
                        hunk.in_replace_block = false;
                        hunk.old_rem -= 1;
                        hunk.new_rem -= 1;
                        hunk.old_line = hunk.old_line.saturating_add(1);
                        hunk.new_line = hunk.new_line.saturating_add(1);
                        continue;
                    }
                    b'+' => {
                        if hunk.new_rem == 0 {
                            return Err(IrError::invalid(
                                "invalid_unified_diff",
                                "unexpected `+` line exceeding hunk new-file line count",
                            ));
                        }
                        hunk.saw_body = true;
                        hunk.new_rem -= 1;
                        // 純挿入ハンク（直前が `-` 置換でない場合）でも変更前ロック済みアンカーを
                        // 取りこぼさないよう旧側境界行を記録する（置換直後は `-` 側が旧行を記録済み）
                        if !hunk.in_replace_block {
                            hunk.old_body_lines.push(hunk.old_line.max(1));
                        }
                        hunk.new_body_lines.push(hunk.new_line.max(1));
                        hunk.new_line = hunk.new_line.saturating_add(1);
                        continue;
                    }
                    b'-' => {
                        if hunk.old_rem == 0 {
                            return Err(IrError::invalid(
                                "invalid_unified_diff",
                                "unexpected `-` line exceeding hunk old-file line count",
                            ));
                        }
                        hunk.saw_body = true;
                        hunk.in_replace_block = true;
                        hunk.old_rem -= 1;
                        hunk.old_body_lines.push(hunk.old_line.max(1));
                        // relocate 済み新座標アンカーとの照合用に新側境界行も記録する
                        hunk.new_body_lines.push(hunk.new_line.max(1));
                        hunk.old_line = hunk.old_line.saturating_add(1);
                        continue;
                    }
                    b'\\' => {
                        continue;
                    }
                    _ => {
                        return Err(IrError::invalid(
                            "invalid_unified_diff",
                            format!("corrupted line inside unified diff hunk body: `{line}`"),
                        ));
                    }
                }
            } else if hunk.old_rem > 0 && hunk.new_rem > 0 {
                // 空行（先頭スペースが省略されたコンテキスト行）
                hunk.saw_body = true;
                hunk.in_replace_block = false;
                hunk.old_rem -= 1;
                hunk.new_rem -= 1;
                hunk.old_line = hunk.old_line.saturating_add(1);
                hunk.new_line = hunk.new_line.saturating_add(1);
                continue;
            } else {
                return Err(IrError::invalid(
                    "invalid_unified_diff",
                    "unexpected empty line inside unified diff hunk body",
                ));
            }
        }
        if cur_hunk.is_some() && line.starts_with('\\') {
            continue;
        }
        if let Some(rest) = line.strip_prefix("diff --git ") {
            finalize_prev_file(
                &mut cur_hunk,
                &cur_old_path,
                &cur_new_path,
                &mut per_file,
                &mut whole_files,
                saw_minus_header,
                saw_plus_header,
                cur_file_had_hunk,
                cur_git_had_meta_change,
                &git_old_path,
                &git_new_path,
                &mut saw_any_change,
            )?;
            let (go, gn) = parse_diff_git_header_paths(rest);
            git_old_path = go;
            git_new_path = gn;
            cur_old_path = None;
            cur_new_path = None;
            cur_file_had_hunk = false;
            saw_minus_header = false;
            saw_plus_header = false;
            cur_git_had_meta_change = false;
            in_git_binary_patch = false;
            continue;
        }
        if in_git_binary_patch {
            continue;
        }
        if let Some((bo, bn)) = parse_binary_files_differ_line(line) {
            if let Some(p) = bo {
                whole_files.insert(p);
                saw_any_change = true;
                cur_file_had_hunk = true;
            }
            if let Some(p) = bn {
                whole_files.insert(p);
                saw_any_change = true;
                cur_file_had_hunk = true;
            }
            continue;
        }
        if line == "GIT binary patch" {
            if let Some(p) = &git_old_path {
                whole_files.insert(p.clone());
                saw_any_change = true;
                cur_file_had_hunk = true;
            }
            if let Some(p) = &git_new_path {
                whole_files.insert(p.clone());
                saw_any_change = true;
                cur_file_had_hunk = true;
            }
            in_git_binary_patch = true;
            continue;
        }
        if line.starts_with("new file mode ")
            || line.starts_with("deleted file mode ")
            || line.starts_with("old mode ")
            || line.starts_with("new mode ")
        {
            cur_git_had_meta_change = true;
            continue;
        }
        if let Some(rest) = line.strip_prefix("rename from ") {
            // `rename from` は `a/` プレフィックスを持たないためそのまま正規化する（R3 Major-2）
            if let Some(old_p) = normalize_plain_diff_path(rest) {
                whole_files.insert(old_p);
                saw_any_change = true;
                cur_file_had_hunk = true;
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("rename to ") {
            if let Some(new_p) = normalize_plain_diff_path(rest) {
                whole_files.insert(new_p);
                saw_any_change = true;
                cur_file_had_hunk = true;
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("--- ") {
            finalize_prev_file(
                &mut cur_hunk,
                &cur_old_path,
                &cur_new_path,
                &mut per_file,
                &mut whole_files,
                saw_minus_header,
                saw_plus_header,
                cur_file_had_hunk,
                false,
                &None,
                &None,
                &mut saw_any_change,
            )?;
            cur_old_path = normalize_diff_header_path(rest, "a/");
            cur_new_path = None;
            cur_file_had_hunk = false;
            saw_minus_header = true;
            saw_plus_header = false;
            continue;
        }
        if let Some(rest) = line.strip_prefix("+++ ") {
            if let Some(hunk) = cur_hunk.take() {
                let path = cur_new_path
                    .as_deref()
                    .or(cur_old_path.as_deref())
                    .unwrap_or("");
                hunk.flush(&mut per_file, path)?;
            }
            if !saw_minus_header || saw_plus_header {
                return Err(IrError::invalid(
                    "invalid_unified_diff",
                    "unified diff `+++` header appeared without matching preceding `---` header",
                ));
            }
            saw_plus_header = true;
            cur_file_had_hunk = false;
            cur_new_path = normalize_diff_header_path(rest, "b/");
            if cur_new_path.is_none()
                && let Some(old_p) = cur_old_path.clone()
            {
                whole_files.insert(old_p);
                saw_any_change = true;
                cur_file_had_hunk = true;
            } else if let (Some(old_p), Some(new_p)) = (&cur_old_path, &cur_new_path)
                && old_p != new_p
            {
                // リネーム＋編集 diff では、旧パスにアンカーされた全宣言を取りこぼさないよう旧パスを全体影響扱いとする
                whole_files.insert(old_p.clone());
            }
            continue;
        }
        if line.starts_with("@@ ") {
            if let Some(hunk) = cur_hunk.take() {
                let path = cur_new_path
                    .as_deref()
                    .or(cur_old_path.as_deref())
                    .unwrap_or("");
                hunk.flush(&mut per_file, path)?;
            }
            let Some(header) = parse_unified_hunk_header(line) else {
                return Err(IrError::invalid(
                    "invalid_unified_diff",
                    format!("malformed unified diff hunk header: `{line}`"),
                ));
            };
            if !saw_minus_header
                || !saw_plus_header
                || (cur_new_path.is_none() && cur_old_path.is_none())
            {
                return Err(IrError::invalid(
                    "invalid_unified_diff",
                    "unified diff hunk appeared without valid `---`/`+++` file headers",
                ));
            }
            cur_hunk = Some(HunkState::new(header));
            saw_any_change = true;
            cur_file_had_hunk = true;
            continue;
        }
        // 完了済みハンク直後にヘッダ（`--- `/`+++ `/`-- ` format-patch 署名区切り等）以外の余剰 `+`/`-` 行が
        // 続いた場合は、ハンクヘッダ行数破損による変更行黙殺を防ぐため fail-closed 拒否する（R6 Minor-1）。
        if cur_hunk.is_some() && (line.starts_with('+') || (line.starts_with('-') && line != "-- "))
        {
            return Err(IrError::invalid(
                "invalid_unified_diff",
                format!("unexpected excess diff body line after hunk ended: `{line}`"),
            ));
        }
    }

    finalize_prev_file(
        &mut cur_hunk,
        &cur_old_path,
        &cur_new_path,
        &mut per_file,
        &mut whole_files,
        saw_minus_header,
        saw_plus_header,
        cur_file_had_hunk,
        cur_git_had_meta_change,
        &git_old_path,
        &git_new_path,
        &mut saw_any_change,
    )?;

    if !saw_any_change {
        return Err(IrError::invalid(
            "invalid_unified_diff",
            "input for `--changed-diff` must be a valid unified diff containing `+++`/`@@` hunks or git file-change headers",
        ));
    }

    let mut out = Vec::new();
    for wf in &whole_files {
        out.push(format!("{wf}:file"));
    }
    for (path, mut ranges) in per_file {
        if whole_files.contains(&path) {
            continue;
        }
        ranges.sort_unstable();
        let mut merged: Vec<(u32, u32)> = Vec::new();
        for (s, e) in ranges {
            if let Some(last) = merged.last_mut()
                && s <= last.1.saturating_add(1)
            {
                last.1 = last.1.max(e);
            } else {
                merged.push((s, e));
            }
        }
        for (s, e) in merged {
            out.push(format!("{path}:{s}-{e}"));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::parse_unified_diff_anchors;

    #[test]
    fn binary_mode_and_empty_file_git_diffs_are_recorded_as_whole_files() {
        let bin_diff = "\
diff --git a/assets/logo.png b/assets/logo.png
index 1111111..2222222 100644
Binary files a/assets/logo.png and b/assets/logo.png differ
";
        assert_eq!(
            parse_unified_diff_anchors(bin_diff).unwrap(),
            vec!["assets/logo.png:file"]
        );

        let mode_diff = "\
diff --git a/scripts/run.sh b/scripts/run.sh
old mode 100644
new mode 100755
";
        assert_eq!(
            parse_unified_diff_anchors(mode_diff).unwrap(),
            vec!["scripts/run.sh:file"]
        );

        let empty_new_diff = "\
diff --git a/src/empty.py b/src/empty.py
new file mode 100644
index 0000000..e69de29
";
        assert_eq!(
            parse_unified_diff_anchors(empty_new_diff).unwrap(),
            vec!["src/empty.py:file"]
        );
    }

    #[test]
    fn rename_from_and_to_preserve_real_a_or_b_leading_directories() {
        let ren_diff = "\
diff --git a/a/auth.rs b/b/auth.rs
similarity index 100%
rename from a/auth.rs
rename to b/auth.rs
";
        assert_eq!(
            parse_unified_diff_anchors(ren_diff).unwrap(),
            vec!["a/auth.rs:file", "b/auth.rs:file"]
        );
    }

    #[test]
    fn shifted_pure_insertion_and_deletion_keep_both_old_and_new_coordinates() {
        let ins_diff = "\
--- a/src/m.py
+++ b/src/m.py
@@ -15,0 +16,10 @@
+l1
+l2
+l3
+l4
+l5
+l6
+l7
+l8
+l9
+l10
@@ -32,0 +43,1 @@
+inside_b
";
        assert_eq!(
            parse_unified_diff_anchors(ins_diff).unwrap(),
            vec!["src/m.py:15-25", "src/m.py:32-32", "src/m.py:43-43"]
        );
    }

    #[test]
    fn hunk_body_with_triple_dash_and_plus_is_not_misread_as_headers() {
        let diff = "\
--- a/src/q.sql
+++ b/src/q.sql
@@ -10,2 +10,2 @@
--- old comment
+++ new comment
 SELECT 1;
";
        assert_eq!(
            parse_unified_diff_anchors(diff).unwrap(),
            vec!["src/q.sql:10-10"]
        );
    }

    #[test]
    fn malformed_missing_plus_truncated_hunk_and_corrupt_body_fail_closed() {
        // 1. `---` の直後に `+++` なしで次の `diff --git` へ遷移 -> fail-closed
        let missing_plus_then_next = "\
--- a/src/first.py
diff --git a/src/second.py b/src/second.py
--- a/src/second.py
+++ b/src/second.py
@@ -1,1 +1,1 @@
-a
+b
";
        assert!(parse_unified_diff_anchors(missing_plus_then_next).is_err());

        // 2. ハンク本文が途中で切断されている -> fail-closed
        let truncated_hunk = "\
--- a/src/x.py
+++ b/src/x.py
@@ -1,3 +1,3 @@
-a
+b
";
        assert!(parse_unified_diff_anchors(truncated_hunk).is_err());

        // 3. ハンク本文中に不正な先頭文字の行がある -> fail-closed
        let corrupt_line = "\
--- a/src/x.py
+++ b/src/x.py
@@ -1,1 +1,1 @@
CORRUPT_LINE
";
        assert!(parse_unified_diff_anchors(corrupt_line).is_err());

        // 4. `---` ヘッダ欠落の `+++` + `@@` のみ -> fail-closed (R5 Minor-2)
        let missing_minus_header = "\
+++ b/src/x.py
@@ -1,1 +1,1 @@
-a
+b
";
        assert!(parse_unified_diff_anchors(missing_minus_header).is_err());

        // 5. ハンク完了後の孤立・重複 `+++` ヘッダ -> fail-closed (R6 Minor-1)
        let orphan_plus_after_hunk = "\
--- a/src/a.py
+++ b/src/a.py
@@ -1,1 +1,1 @@
-a
+b
+++ b/src/orphan.py
@@ -1,1 +1,1 @@
-c
+d
";
        assert!(parse_unified_diff_anchors(orphan_plus_after_hunk).is_err());

        // 6. ハンク行数超過の余剰 `+`/`-` 行 -> fail-closed (R6 Minor-1)
        let excess_hunk_lines = "\
--- a/src/x.py
+++ b/src/x.py
@@ -1,1 +1,1 @@
-a
+b
+extra_uncounted_line
";
        assert!(parse_unified_diff_anchors(excess_hunk_lines).is_err());
    }

    #[test]
    fn file_deletion_diff_emits_only_whole_file_without_phantom_empty_anchor() {
        let del_diff = "\
--- a/src/multi.py
+++ /dev/null
@@ -1,2 +0,0 @@
-line_1 = 1
-line_2 = 2
";
        assert_eq!(
            parse_unified_diff_anchors(del_diff).unwrap(),
            vec!["src/multi.py:file"]
        );
    }

    #[test]
    fn unquoted_paths_with_spaces_in_diff_git_meta_change_stay_intact() {
        let mode_space_diff = "\
diff --git a/my dir/run.sh b/my dir/run.sh
old mode 100644
new mode 100755
";
        assert_eq!(
            parse_unified_diff_anchors(mode_space_diff).unwrap(),
            vec!["my dir/run.sh:file"]
        );
    }
}
