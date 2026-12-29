//! 全コマンド共通 `-H` / `--human` 単一レンダラ（`results.md §4`）。

use archsig_ir::{
    CandidateEntry, EvidenceDoc, IrValue, MissingSlot, NextAction, ResponseEnvelope, WireJson,
    WireJsonExt,
};
use std::fmt::Write;

pub(crate) fn render_human(env: &ResponseEnvelope, full_evidence: Option<&EvidenceDoc>) -> String {
    let mut out = String::new();
    let verdict_tag = env.verdict.as_str().to_ascii_uppercase();
    if let Some(h) = &env.handle {
        let _ = writeln!(
            out,
            "[{verdict_tag}] {} ({h}) — exit {}",
            env.command, env.exit_code
        );
    } else {
        let _ = writeln!(
            out,
            "[{verdict_tag}] {} — exit {}",
            env.command, env.exit_code
        );
    }
    let _ = writeln!(
        out,
        "Summary: {}",
        demangle_internal_names_in_text(&env.summary)
    );
    if env.command == "explain" && env.verdict == archsig_ir::Verdict::Established {
        return render_explain_human(&mut out, env, full_evidence);
    }
    if let Some(ik) = env.interrupt_kind {
        let _ = writeln!(out, "Interrupt: {}", ik.as_str());
    }

    if !env.findings.is_empty() {
        let _ = writeln!(out, "\nFindings ({}):", env.findings.len());
        for (i, f) in env.findings.iter().enumerate() {
            let tag = human_finding_tag(f);
            let title_disp = demangle_internal_names_in_text(&f.title);
            let _ = writeln!(out, "  {}. [{tag}] {title_disp} ({})", i + 1, f.code);
            for loc in &f.locations {
                let _ = writeln!(
                    out,
                    "     at {}:{}-{} [{} / {}]",
                    loc.path,
                    loc.line_start,
                    loc.line_end,
                    loc.origin_mode.as_str(),
                    loc.origin_kind.as_str()
                );
            }
            if let WireJson::Obj(dmap) = &f.detail
                && !dmap.is_empty()
            {
                if f.code == "cli_help" {
                    render_cli_help_detail(&mut out, dmap);
                } else if f.code == "workspace_status" {
                    render_workspace_status_detail(&mut out, dmap);
                } else if matches!(
                    f.code.as_str(),
                    "tla_invariant_violated"
                        | "tla_deadlock_reached"
                        | "tla_liveness_violated"
                        | "tla_bound_exceeded"
                ) {
                    render_tla_finding_detail(&mut out, dmap);
                } else {
                    let is_why_not = f.code.as_str().starts_with("why_not_");
                    let pairs: Vec<String> = dmap
                        .iter()
                        .filter(|(k, v)| {
                            if k.as_str() == "detail"
                                && let WireJson::Str(s) = v
                                && (s == &f.title
                                    || demangle_internal_names_in_text(s) == title_disp)
                            {
                                return false;
                            }
                            if is_why_not
                                && k.as_str() == "expression"
                                && let WireJson::Str(s) = v
                                && f.title.contains(s.as_str())
                            {
                                return false;
                            }
                            true
                        })
                        .map(|(k, v)| {
                            format!(
                                "{k}={}",
                                format_wire_summary_depth(v, 0, !is_path_field_key(k))
                            )
                        })
                        .collect();
                    if !pairs.is_empty() {
                        let _ = writeln!(out, "     detail: {}", pairs.join(", "));
                    }
                }
            }
        }
    }

    render_candidates_section(&mut out, &env.candidates);
    render_missing_slots_section(&mut out, &env.missing_slots);
    render_next_actions_section(&mut out, &env.next_actions);

    if !env.issues.is_empty() {
        let _ = writeln!(out, "\nIssues ({}):", env.issues.len());
        for iss in &env.issues {
            let loc = match (&iss.path, iss.line, iss.col) {
                (Some(p), Some(l), Some(c)) => format!(" ({p}:{l}:{c})"),
                (Some(p), Some(l), None) => format!(" ({p}:{l})"),
                (Some(p), None, _) => format!(" ({p})"),
                _ => String::new(),
            };
            let _ = writeln!(out, "  - [{}]{loc} {}", iss.code, iss.message);
        }
    }

    if let Some(ps) = &env.proof_scope {
        let backends: Vec<&str> = ps.backends_used.iter().map(|b| b.as_str()).collect();
        let _ = writeln!(
            out,
            "\nScope: {} | backends=[{}] | freshness={} | bounded={} | verified={}",
            ps.scope_kind.as_str(),
            backends.join(", "),
            ps.source_freshness.as_str(),
            ps.bounded,
            ps.reevaluation_verified
        );
    }

    if let (Some(er), Some(h)) = (&env.evidence_ref, &env.handle) {
        let _ = writeln!(
            out,
            "Evidence: {er} (inspect via `archsig show {h} --evidence`)"
        );
    }
    render_full_evidence_section(&mut out, full_evidence);

    out.trim_end().to_owned()
}

fn render_cli_help_detail(out: &mut String, dmap: &archsig_ir::WireJsonObject) {
    if let Some(WireJson::Str(gf)) = dmap.get("global_flags") {
        let _ = writeln!(out, "     global_flags: {gf}");
    }
    if let Some(WireJson::Arr(cmds)) = dmap.get("commands") {
        for c in cmds {
            if let WireJson::Obj(co) = c {
                let name = co.get("command").map_or_else(String::new, compact_wire);
                let usage = co.get("usage").map_or_else(String::new, compact_wire);
                if let Some(WireJson::Str(sum)) = co.get("summary")
                    && !sum.is_empty()
                {
                    let _ = writeln!(out, "     - {name}: {usage} — {sum}");
                } else {
                    let _ = writeln!(out, "     - {name}: {usage}");
                }
            }
        }
    }
    if let Some(WireJson::Arr(modes)) = dmap.get("modes") {
        for m in modes {
            if let WireJson::Obj(mo) = m {
                let mname = mo.get("mode").map_or("", |v| match v {
                    WireJson::Str(s) => s.as_str(),
                    _ => "",
                });
                let mopts = mo.get("options").map_or("", |v| match v {
                    WireJson::Str(s) => s.as_str(),
                    _ => "",
                });
                let _ = writeln!(out, "     mode [{mname}]: {mopts}");
            }
        }
    }
}

fn render_workspace_status_detail(out: &mut String, dmap: &archsig_ir::WireJsonObject) {
    if let (Some(WireJson::Str(fresh)), Some(WireJson::Str(dig))) =
        (dmap.get("freshness"), dmap.get("ir_digest"))
    {
        let _ = writeln!(out, "     freshness={fresh}, ir_digest={dig}");
    }
    if let Some(WireJson::Arr(schemas)) = dmap.get("schemas") {
        let names: Vec<String> = schemas
            .iter()
            .filter_map(|s| match s {
                WireJson::Obj(so) => {
                    let n = so.get("name").map_or_else(String::new, compact_wire);
                    let v = so.get("version").map_or_else(String::new, compact_wire);
                    Some(format!("{n}(v{v})"))
                }
                _ => None,
            })
            .collect();
        let _ = writeln!(out, "     schemas: [{}]", names.join(", "));
    }
    if let Some(WireJson::Arr(snaps)) = dmap.get("snapshots") {
        let names: Vec<String> = snaps.iter().map(compact_wire).collect();
        let _ = writeln!(out, "     snapshots: [{}]", names.join(", "));
    }
    if let Some(WireJson::Arr(decls)) = dmap.get("declarations") {
        let items: Vec<String> = decls
            .iter()
            .take(12)
            .filter_map(|d| match d {
                WireJson::Obj(do_) => {
                    let k = do_.get("kind").map_or_else(String::new, compact_wire);
                    let q = do_.get("qname").map_or_else(String::new, compact_wire);
                    Some(format!("{k} {q}"))
                }
                _ => None,
            })
            .collect();
        let suffix = if decls.len() > 12 {
            format!(", ... (+{} more)", decls.len() - 12)
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "     declarations ({}): [{}{}]",
            decls.len(),
            items.join(", "),
            suffix
        );
    }
}

fn render_tla_finding_detail(out: &mut String, dmap: &archsig_ir::WireJsonObject) {
    let mut meta_parts = Vec::new();
    for key in [
        "module",
        "correspondence_kind",
        "tlc_verdict",
        "snapshot_id",
        "violated_law",
        "violated_view",
        "states_generated",
        "distinct_states",
        "depth",
    ] {
        if let Some(v) = dmap.get(key) {
            meta_parts.push(format!("{key}={}", compact_wire(v)));
        }
    }
    if !meta_parts.is_empty() {
        let _ = writeln!(out, "     {}", meta_parts.join(" | "));
    }
    if let Some(WireJson::Arr(ex_arr)) = dmap.get("exceeded_variables")
        && !ex_arr.is_empty()
    {
        let _ = writeln!(out, "     Exceeded bounds ({}):", ex_arr.len());
        for item in ex_arr {
            if let WireJson::Obj(eo) = item {
                let subj = eo.get("subject").map_or_else(String::new, compact_wire);
                let field = eo.get("short_field").map_or_else(String::new, compact_wire);
                let obs = eo
                    .get("observed_value")
                    .map_or_else(String::new, compact_wire);
                let dmin = eo
                    .get("declared_min")
                    .map_or_else(String::new, compact_wire);
                let dmax = eo
                    .get("declared_max")
                    .map_or_else(String::new, compact_wire);
                let smin = eo
                    .get("suggested_min")
                    .map_or_else(String::new, compact_wire);
                let smax = eo
                    .get("suggested_max")
                    .map_or_else(String::new, compact_wire);
                let _ = writeln!(
                    out,
                    "       - {subj}.{field} = {obs} (declared {dmin}..{dmax}, suggested {smin}..{smax})"
                );
            }
        }
    }
    if let Some(WireJson::Arr(steps)) = dmap.get("trace_steps")
        && !steps.is_empty()
    {
        let _ = writeln!(out, "     Timeline ({} step(s)):", steps.len());
        for st in steps {
            if let WireJson::Obj(so) = st {
                let num = so.get("step").map_or_else(|| "?".to_owned(), compact_wire);
                let act = so.get("action").map_or_else(String::new, compact_wire);
                let op_note = so
                    .get("archsig_operation")
                    .map(|v| format!(" [{}]", compact_wire(v)))
                    .unwrap_or_default();
                let diff_entries: Vec<String> = match so.get("diff") {
                    Some(WireJson::Obj(dm)) if !dm.is_empty() => dm
                        .iter()
                        .map(|(slot, ch)| {
                            if let WireJson::Obj(co) = ch {
                                let from = co.get("from").map_or_else(String::new, compact_wire);
                                let to = co.get("to").map_or_else(String::new, compact_wire);
                                format!("{slot}: {from} -> {to}")
                            } else {
                                format!("{slot}={}", compact_wire(ch))
                            }
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                let state_entries: Vec<String> = match so.get("state") {
                    Some(WireJson::Obj(sm)) => sm
                        .iter()
                        .map(|(k, v)| format!("{k}={}", compact_wire(v)))
                        .collect(),
                    _ => Vec::new(),
                };
                if diff_entries.is_empty() {
                    let _ = writeln!(
                        out,
                        "       State {num} <{act}>{op_note}: {}",
                        state_entries.join(", ")
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "       State {num} <{act}>{op_note}: {} [delta: {}]",
                        state_entries.join(", "),
                        diff_entries.join(", ")
                    );
                }
            }
        }
        if let Some(loop_st) = dmap.get("lasso_loop_start") {
            let stuttering = matches!(dmap.get("lasso_stuttering"), Some(WireJson::Bool(true)));
            if stuttering {
                let _ = writeln!(
                    out,
                    "       ... (stuttering cycle at State {})",
                    compact_wire(loop_st)
                );
            } else {
                let back_op = dmap
                    .get("archsig_lasso_back_operation")
                    .or_else(|| dmap.get("lasso_back_action"))
                    .and_then(|v| match v {
                        WireJson::Str(s) => Some(s.as_str()),
                        _ => None,
                    });
                if let Some(op) = back_op {
                    let _ = writeln!(
                        out,
                        "       ... (lasso loop back to State {} via {op})",
                        compact_wire(loop_st)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "       ... (lasso loop back to State {})",
                        compact_wire(loop_st)
                    );
                }
            }
        }
    }
}

fn render_candidates_section(out: &mut String, candidates: &[CandidateEntry]) {
    if candidates.is_empty() {
        return;
    }
    if candidates.iter().all(|c| c.kind == "test_case") {
        let _ = writeln!(
            out,
            "\n## Test Design Specification ({} cases)\n",
            candidates.len()
        );
        let _ = writeln!(
            out,
            "| ID | Category | Law | Given | When | Then | Observed Slots | Anchors |"
        );
        let _ = writeln!(out, "| --- | --- | --- | --- | --- | --- | --- | --- |");
        let esc = |s: String| s.replace('|', "\\|").replace('\n', " ");
        for c in candidates {
            if let WireJson::Obj(pmap) = &c.payload {
                let id = pmap.get("id").map_or_else(String::new, compact_wire);
                let cat = pmap.get("category").map_or_else(String::new, compact_wire);
                let law = pmap.get("law_decl").map_or_else(String::new, compact_wire);
                let given = match pmap.get("given") {
                    Some(WireJson::Obj(gmap)) => gmap
                        .iter()
                        .map(|(k, v)| format!("{k}={}", compact_wire(v)))
                        .collect::<Vec<_>>()
                        .join(", "),
                    _ => String::new(),
                };
                let when = pmap.get("when").map_or_else(String::new, compact_wire);
                let then_txt = match pmap.get("then") {
                    Some(WireJson::Obj(tmap)) => {
                        let ev = tmap
                            .get("expected_verdict")
                            .map_or_else(String::new, compact_wire);
                        let dt = tmap.get("detail").map_or_else(String::new, compact_wire);
                        format!("{ev}: {dt}")
                    }
                    _ => String::new(),
                };
                let obs = match pmap.get("observed_slots") {
                    Some(WireJson::Arr(arr)) => {
                        arr.iter().map(compact_wire).collect::<Vec<_>>().join(", ")
                    }
                    _ => String::new(),
                };
                let anchors = match pmap.get("source_anchors") {
                    Some(WireJson::Arr(arr)) => {
                        arr.iter().map(compact_wire).collect::<Vec<_>>().join(", ")
                    }
                    _ => String::new(),
                };
                let _ = writeln!(
                    out,
                    "| {} | {} | {} | {} | {} | {} | {} | {} |",
                    esc(id),
                    esc(cat),
                    esc(law),
                    esc(given),
                    esc(when),
                    esc(then_txt),
                    esc(obs),
                    esc(anchors)
                );
            }
        }
        return;
    }
    let _ = writeln!(out, "\nCandidates ({}):", candidates.len());
    for c in candidates {
        let cost_str = c
            .cost
            .as_deref()
            .filter(|x| !c.label.contains(&format!("(cost={x})")))
            .map_or_else(String::new, |x| format!(" (cost={x})"));
        let _ = writeln!(
            out,
            "  #{}: [{}] {}{}",
            c.index,
            c.kind,
            demangle_internal_names_in_text(&c.label),
            cost_str
        );
        if c.kind == "adaptive_decision_tree"
            && let WireJson::Obj(pmap) = &c.payload
        {
            let pre_obs = pmap
                .get("pre_observation_common_solution")
                .map_or_else(|| "unknown".to_owned(), compact_wire);
            let dec = pmap
                .get("adaptive_tree_decidable")
                .map_or_else(|| "unknown".to_owned(), compact_wire);
            let ac = pmap
                .get("adaptive_optimal_cost")
                .map_or_else(|| "?".to_owned(), compact_wire);
            let sc = pmap
                .get("static_optimal_cost")
                .map_or_else(|| "?".to_owned(), compact_wire);
            let _ = writeln!(
                out,
                "     pre_observation_common_solution={pre_obs} | adaptive_tree_decidable={dec} | adaptive_cost={ac} vs static_cost={sc}"
            );
            if let Some(tree) = pmap.get("tree")
                && !matches!(tree, WireJson::Null)
            {
                render_adaptive_tree_node(out, tree, "     ");
            }
        }
        if let WireJson::Obj(pmap) = &c.payload
            && let Some(assigns_val) = pmap.get("assignments")
        {
            match assigns_val {
                WireJson::Arr(assigns) if !assigns.is_empty() => {
                    let changed_scope_set: Option<std::collections::BTreeSet<String>> =
                        pmap.get("changed_scope").and_then(|v| match v {
                            WireJson::Arr(arr) => Some(
                                arr.iter()
                                    .filter_map(|x| match x {
                                        WireJson::Str(s) => Some(s.clone()),
                                        _ => None,
                                    })
                                    .collect(),
                            ),
                            _ => None,
                        });
                    let mut diffs = Vec::with_capacity(assigns.len());
                    for a in assigns {
                        if let WireJson::Obj(ao) = a {
                            let s = ao.get("subject").map_or_else(String::new, compact_wire);
                            let f = ao.get("field").map_or_else(String::new, compact_wire);
                            let v = ao
                                .get("value")
                                .map_or_else(String::new, format_assignment_value_human);
                            if !s.is_empty() && !f.is_empty() {
                                let key = format!("{s}.{f}");
                                if changed_scope_set
                                    .as_ref()
                                    .is_none_or(|set| set.contains(&key))
                                {
                                    diffs.push(format!("{key}={v}"));
                                }
                            }
                        }
                    }
                    if !diffs.is_empty() {
                        let _ = writeln!(out, "     changes: {}", diffs.join(", "));
                    }
                }
                WireJson::Obj(amap) if !amap.is_empty() => {
                    // `triage` / `triage --compare` の `WireJson::Obj` 形式 `assignments` を人間向けに表示する（R3 Minor-6）。
                    let mut pairs = Vec::with_capacity(amap.len());
                    for (k, v) in amap {
                        pairs.push(format!("{k}={}", format_assignment_value_human(v)));
                    }
                    let _ = writeln!(out, "     assignments: {}", pairs.join(", "));
                }
                _ => {}
            }
        }
    }
}

fn render_adaptive_tree_node(out: &mut String, node: &WireJson, indent: &str) {
    let WireJson::Obj(map) = node else {
        return;
    };
    match map.get("kind") {
        Some(WireJson::Str(k)) if k == "branch" => {
            let q = map
                .get("query_id")
                .map_or_else(|| "?".to_owned(), compact_wire);
            let qc = map
                .get("query_cost")
                .map_or_else(|| "?".to_owned(), compact_wire);
            let wc = map
                .get("worst_subtree_cost")
                .map_or_else(|| "?".to_owned(), compact_wire);
            let _ = writeln!(out, "{indent}? {q} (cost={qc}, worst={wc})");
            if let Some(WireJson::Obj(children)) = map.get("children") {
                let child_indent = format!("{indent}    ");
                for (ans, child) in children {
                    let _ = writeln!(out, "{indent}  = {ans}:");
                    render_adaptive_tree_node(out, child, &child_indent);
                }
            }
        }
        Some(WireJson::Str(k)) if k == "leaf" => {
            let output = map.get("output").map_or_else(String::new, compact_wire);
            let cands = match map.get("candidates") {
                Some(WireJson::Arr(arr)) => {
                    arr.iter().map(compact_wire).collect::<Vec<_>>().join(", ")
                }
                _ => String::new(),
            };
            let _ = writeln!(out, "{indent}=> [{cands}] (output: {output})");
        }
        _ => {}
    }
}

fn render_missing_slots_section(out: &mut String, missing_slots: &[MissingSlot]) {
    if missing_slots.is_empty() {
        return;
    }
    let _ = writeln!(out, "\nMissing Slots ({}):", missing_slots.len());
    for ms in missing_slots {
        let _ = writeln!(
            out,
            "  - @{}/{} . {} ({})",
            ms.snapshot, ms.subject, ms.field, ms.field_type
        );
        for loc in &ms.suggested_locations {
            let _ = writeln!(
                out,
                "    at {}:{}-{} [{} / {}]",
                loc.path,
                loc.line_start,
                loc.line_end,
                loc.origin_mode.as_str(),
                loc.origin_kind.as_str()
            );
        }
    }
}

fn render_next_actions_section(out: &mut String, next_actions: &[NextAction]) {
    if next_actions.is_empty() {
        return;
    }
    let _ = writeln!(out, "\nNext Actions ({}):", next_actions.len());
    for act in next_actions {
        match act {
            NextAction::RunCommand { command, reason } => {
                let _ = writeln!(
                    out,
                    "  - [run_command] {command}\n    {}",
                    demangle_internal_names_in_text(reason)
                );
            }
            NextAction::RecordObservation {
                snapshot,
                subject,
                field,
                reason,
                suggested_locations,
            } => {
                let _ = writeln!(
                    out,
                    "  - [record_observation] @{snapshot}/{subject}.{field}\n    {}",
                    demangle_internal_names_in_text(reason)
                );
                for loc in suggested_locations {
                    let _ = writeln!(
                        out,
                        "    at {}:{}-{} [{} / {}]",
                        loc.path,
                        loc.line_start,
                        loc.line_end,
                        loc.origin_mode.as_str(),
                        loc.origin_kind.as_str()
                    );
                }
            }
            NextAction::RunTla { command, reason } => {
                let _ = writeln!(
                    out,
                    "  - [run_tla] {command}\n    {}",
                    demangle_internal_names_in_text(reason)
                );
            }
            NextAction::AdjustLimit {
                limit_name,
                current,
                observed,
                command,
            } => {
                let _ = writeln!(
                    out,
                    "  - [adjust_limit] {limit_name} (current={current}, observed={observed}): {command}"
                );
            }
            NextAction::AskHuman {
                gate,
                options,
                reason,
            } => {
                let _ = writeln!(
                    out,
                    "  - [ask_human: {}] options=[{}]\n    {}",
                    gate.as_str(),
                    options.join(", "),
                    demangle_internal_names_in_text(reason)
                );
            }
        }
    }
}

fn render_full_evidence_section(out: &mut String, full_evidence: Option<&EvidenceDoc>) {
    let Some(ev) = full_evidence else {
        return;
    };
    let _ = writeln!(
        out,
        "\nFull Evidence: ir_digest={} | checks={} | certs={}",
        ev.ir_digest,
        ev.applicability_checks.len(),
        ev.certificates.len()
    );
    for ch in &ev.applicability_checks {
        let tag = if ch.passed { "PASS" } else { "FAIL" };
        let _ = writeln!(
            out,
            "  - check [{tag}] {}: {}",
            ch.name,
            demangle_internal_names_in_text(&ch.detail)
        );
    }
    for (k, v) in &ev.certificates {
        let _ = writeln!(out, "  - cert `{k}`: {}", format_wire_summary(v));
    }
}

fn human_finding_tag(f: &archsig_ir::Finding) -> String {
    match f.code.as_str() {
        "cli_help"
        | "version_info"
        | "workspace_initialized"
        | "workspace_status"
        | "stored_handle"
        | "evidence_doc"
        | "handle_candidate"
        | "explain_observed_facts"
        | "explain_applicability"
        | "explain_backend_and_evidence"
        | "explain_reevaluation"
        | "lock_updated"
        | "lock_ok"
        | "lock_relocated"
        | "lock_rehashed"
        | "fmt_ok"
        | "record_applied"
        | "tla_exported"
        | "tla_verified_bounded" => f.severity.as_str().to_owned(),
        "impacted_law_decl" => format!("impact / {}", f.severity.as_str()),
        _ => format!("{} / {}", f.kind.as_str(), f.severity.as_str()),
    }
}

fn try_demangle_internal_ident(tok: &str) -> Option<String> {
    let rest = tok
        .strip_prefix("v_")
        .or_else(|| tok.strip_prefix("ext_"))
        .or_else(|| tok.strip_prefix("s_"))
        .or_else(|| tok.strip_prefix("b_"))
        .or_else(|| tok.strip_prefix("a_"))?;
    let parts: Vec<&str> = rest.split('_').collect();
    if parts.len() < 3 {
        return None;
    }
    let mut upper_count = 0usize;
    for part in &parts {
        let first = part.as_bytes().first().copied()?;
        if first.is_ascii_uppercase() && part.bytes().all(|b| b.is_ascii_alphanumeric()) {
            upper_count += 1;
        } else {
            break;
        }
    }
    if upper_count < 2 || upper_count >= parts.len() {
        return None;
    }
    let field_parts = &parts[upper_count..];
    let first_field_byte = field_parts[0].as_bytes().first().copied()?;
    if !first_field_byte.is_ascii_lowercase() {
        return None;
    }
    if !field_parts
        .iter()
        .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_alphanumeric()))
    {
        return None;
    }
    let entity = parts[upper_count - 1];
    let field = field_parts.join("_");
    Some(format!("{entity}.{field}"))
}

fn is_path_field_key(key: &str) -> bool {
    matches!(
        key,
        "path"
            | "anchor_path"
            | "workspace"
            | "root"
            | "source_anchors"
            | "changed_anchors"
            | "matched_anchors"
            | "unmodeled_paths"
    )
}

fn demangle_internal_names_in_text(text: &str) -> String {
    if !text.contains('_') {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len());
    let mut chars = text.char_indices().peekable();
    while let Some(&(start, ch)) = chars.peek() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            let mut end = start;
            while let Some(&(i, c)) = chars.peek() {
                if c.is_ascii_alphanumeric() || c == '_' {
                    end = i + c.len_utf8();
                    chars.next();
                } else {
                    break;
                }
            }
            let tok = &text[start..end];
            let bytes = text.as_bytes();
            let prev_is_path = start > 0 && matches!(bytes[start - 1], b'/' | b'\\');
            let next_is_path = bytes.get(end).is_some_and(|&b| {
                matches!(b, b'/' | b'\\')
                    || (b == b'.' && bytes.get(end + 1).is_some_and(u8::is_ascii_alphanumeric))
            });
            if !prev_is_path
                && !next_is_path
                && let Some(demangled) = try_demangle_internal_ident(tok)
            {
                out.push_str(&demangled);
            } else {
                out.push_str(tok);
            }
        } else {
            out.push(ch);
            chars.next();
        }
    }
    out
}

fn format_assignment_value_human(v: &WireJson) -> String {
    match archsig_ir::overlay::decode_wire_opt_ir_value(v) {
        Ok(Some(ir_val)) => format_ir_value_human(&ir_val),
        Ok(None) => "missing".to_owned(),
        Err(_) => format_wire_summary(v),
    }
}

fn format_ir_value_human(val: &IrValue) -> String {
    match val {
        IrValue::Unit => "()".to_owned(),
        IrValue::Bool(b) => b.to_string(),
        IrValue::Str(s) => format!("{s:?}"),
        IrValue::Int(n) => n.to_string(),
        IrValue::Rat(r) => {
            let den = r.den().to_string();
            if den == "1" {
                r.num().to_string()
            } else {
                format!("{}/{}", r.num(), den)
            }
        }
        IrValue::Fp { value, modulus } => format!("{value} mod {modulus}"),
        IrValue::SubjectRef { snapshot, subject } => format!("@{snapshot}/{subject}"),
        IrValue::SelfSubjectRef(subject) => subject.clone(),
        IrValue::Ident(id) => id.clone(),
        IrValue::None => "none".to_owned(),
        IrValue::Some(inner) => format!("some({})", format_ir_value_human(inner)),
        IrValue::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(format_ir_value_human).collect();
            format!("({})", parts.join(", "))
        }
        IrValue::List(items) => {
            let parts: Vec<String> = items.iter().map(format_ir_value_human).collect();
            format!("[{}]", parts.join(", "))
        }
        IrValue::Set(items) => {
            let parts: Vec<String> = items.iter().map(format_ir_value_human).collect();
            format!("#{{{}}}", parts.join(", "))
        }
        IrValue::Map(entries) => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", format_ir_value_human(k), format_ir_value_human(v)))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
        IrValue::Ctor { path, args } => {
            if args.is_empty() {
                path.clone()
            } else {
                let parts: Vec<String> = args.iter().map(format_ir_value_human).collect();
                format!("{path}({})", parts.join(", "))
            }
        }
        IrValue::Fn {
            params, body_repr, ..
        } => format!("fn({}) => {body_repr}", params.join(", ")),
    }
}

fn format_wire_summary(v: &WireJson) -> String {
    format_wire_summary_depth(v, 0, true)
}

fn format_wire_summary_depth(v: &WireJson, depth: usize, demangle: bool) -> String {
    const MAX_DEPTH: usize = 3;
    const MAX_INLINE_LEN: usize = 280;
    match v {
        WireJson::Null => "null".to_owned(),
        WireJson::Bool(b) => b.to_string(),
        WireJson::Int(i) => i.to_string(),
        WireJson::Nat(n) => n.to_string(),
        WireJson::Str(s) => {
            if demangle {
                demangle_internal_names_in_text(s)
            } else {
                s.clone()
            }
        }
        WireJson::Arr(items) => {
            if items.is_empty() {
                return "[]".to_owned();
            }
            if depth < MAX_DEPTH && items.len() <= 8 {
                let parts: Vec<String> = items
                    .iter()
                    .map(|it| format_wire_summary_depth(it, depth + 1, demangle))
                    .collect();
                let joined = format!("[{}]", parts.join(", "));
                if joined.len() <= MAX_INLINE_LEN {
                    return joined;
                }
            }
            if depth < MAX_DEPTH {
                let preview: Vec<String> = items
                    .iter()
                    .take(3)
                    .map(|it| format_wire_summary_depth(it, depth + 1, demangle))
                    .collect();
                let joined = format!(
                    "[{}, ... (+{} more)]",
                    preview.join(", "),
                    items.len().saturating_sub(3)
                );
                if joined.len() <= MAX_INLINE_LEN {
                    return joined;
                }
            }
            format!("array({} item(s))", items.len())
        }
        WireJson::Obj(map) => {
            if map.is_empty() {
                return "{}".to_owned();
            }
            if depth < MAX_DEPTH && map.len() <= 8 {
                let parts: Vec<String> = map
                    .iter()
                    .map(|(k, val)| {
                        let val_demangle = demangle && !is_path_field_key(k);
                        format!(
                            "{}={}",
                            demangle_internal_names_in_text(k),
                            format_wire_summary_depth(val, depth + 1, val_demangle)
                        )
                    })
                    .collect();
                let joined = format!("{{{}}}", parts.join(", "));
                if joined.len() <= MAX_INLINE_LEN {
                    return joined;
                }
            }
            let preview: Vec<String> = map
                .iter()
                .take(4)
                .map(|(k, val)| {
                    let val_demangle = demangle && !is_path_field_key(k);
                    format!(
                        "{}={}",
                        demangle_internal_names_in_text(k),
                        format_wire_summary_depth(val, depth + 2, val_demangle)
                    )
                })
                .collect();
            let suffix = if map.len() > 4 {
                format!(", ... (+{} more)", map.len() - 4)
            } else {
                String::new()
            };
            format!("{{{}{suffix}}}", preview.join(", "))
        }
    }
}

fn compact_wire(v: &WireJson) -> String {
    match v {
        WireJson::Null => "null".to_owned(),
        WireJson::Bool(b) => b.to_string(),
        WireJson::Int(i) => i.to_string(),
        WireJson::Nat(n) => n.to_string(),
        WireJson::Str(s) => demangle_internal_names_in_text(s),
        WireJson::Arr(_) | WireJson::Obj(_) => format_wire_summary(v),
    }
}

fn render_explain_human(
    out: &mut String,
    env: &ResponseEnvelope,
    full_evidence: Option<&EvidenceDoc>,
) -> String {
    for f in &env.findings {
        let Ok(dmap) = f.detail.as_obj("explain.detail") else {
            continue;
        };
        match f.code.as_str() {
            "explain_observed_facts" => {
                let sync = dmap.get("ir_sync").map(compact_wire).unwrap_or_default();
                let count = dmap.get("fact_count").map(compact_wire).unwrap_or_default();
                let total = dmap
                    .get("total_fact_count")
                    .map(compact_wire)
                    .unwrap_or_else(|| count.clone());
                let missing = dmap
                    .get("missing_fact_count")
                    .map(compact_wire)
                    .unwrap_or_else(|| "0".to_owned());
                let scope = dmap
                    .get("facts_scope")
                    .map(compact_wire)
                    .unwrap_or_default();
                let truncated = matches!(dmap.get("truncated"), Some(WireJson::Bool(true)));
                let omitted = dmap
                    .get("omitted_count")
                    .map(compact_wire)
                    .unwrap_or_else(|| "0".to_owned());
                let trunc_note = if truncated {
                    format!(", truncated: showing {count}/{total}, omitted={omitted}")
                } else {
                    String::new()
                };
                let _ = writeln!(
                    out,
                    "\n1. Observed Facts & Sources (count={count}/{total}, missing={missing}, scope={scope}, ir_sync={sync}{trunc_note}):"
                );
                if sync == "drifted" {
                    let _ = writeln!(
                        out,
                        "   ! WARNING [DRIFTED]: workspace IR has changed since this handle was generated; re-run the command to refresh"
                    );
                }
                if let Some(WireJson::Str(err_msg)) = dmap.get("ir_sync_error") {
                    let _ = writeln!(out, "   ! workspace sync error: {err_msg}");
                }
                if let Some(WireJson::Arr(facts)) = dmap.get("facts") {
                    for fact in facts {
                        if let WireJson::Obj(fo) = fact {
                            let snap = fo.get("snapshot").map(compact_wire).unwrap_or_default();
                            let subj = fo.get("subject").map(compact_wire).unwrap_or_default();
                            let fld = fo.get("field").map(compact_wire).unwrap_or_default();
                            let val = fo.get("value").map(compact_wire).unwrap_or_default();
                            let state = fo
                                .get("state")
                                .map(compact_wire)
                                .unwrap_or_else(|| "observed".to_owned());
                            let om = fo.get("origin_mode").map(compact_wire).unwrap_or_default();
                            let ok = fo.get("origin_kind").map(compact_wire).unwrap_or_default();
                            let oid = fo.get("origin_id").map(compact_wire).unwrap_or_default();
                            let loc =
                                match (fo.get("path"), fo.get("line_start"), fo.get("line_end")) {
                                    (
                                        Some(WireJson::Str(p)),
                                        Some(WireJson::Nat(ls)),
                                        Some(WireJson::Nat(le)),
                                    ) => format!(" at {p}:{ls}-{le}"),
                                    (Some(WireJson::Str(p)), _, _) => format!(" at {p}"),
                                    _ => String::new(),
                                };
                            let ftype = fo.get("field_type").map_or_else(String::new, compact_wire);
                            if state == "missing" {
                                if ftype.is_empty() {
                                    let _ = writeln!(
                                        out,
                                        "   - @{snap}/{subj}.{fld} = missing [unobserved]{loc}"
                                    );
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "   - @{snap}/{subj}.{fld} = missing ({ftype}) [unobserved]{loc}"
                                    );
                                }
                            } else {
                                let _ = writeln!(
                                    out,
                                    "   - @{snap}/{subj}.{fld} = {val} [{om} / {ok}, origin={oid}]{loc}"
                                );
                            }
                        }
                    }
                }
            }
            "explain_applicability" => {
                let sat = dmap
                    .get("applicability_satisfied")
                    .map(compact_wire)
                    .unwrap_or_default();
                let _ = writeln!(out, "\n2. Applicability Checks (satisfied={sat}):");
                if let Some(WireJson::Arr(checks)) = dmap.get("checks") {
                    if checks.is_empty() {
                        let _ = writeln!(out, "   - (no applicability checks recorded)");
                    }
                    for ch in checks {
                        if let WireJson::Obj(co) = ch {
                            let name = co.get("name").map(compact_wire).unwrap_or_default();
                            let passed = matches!(co.get("passed"), Some(WireJson::Bool(true)));
                            let detail = co.get("detail").map(compact_wire).unwrap_or_default();
                            let tag = if passed { "PASS" } else { "FAIL" };
                            let _ = writeln!(out, "   - [{tag}] {name}: {detail}");
                        }
                    }
                }
            }
            "explain_backend_and_evidence" => {
                let _ = writeln!(out, "\n3. Backends & Evidence Summary:");
                if let Some(WireJson::Arr(reasons)) = dmap.get("backend_reasons") {
                    for r in reasons {
                        if let WireJson::Obj(ro) = r {
                            let bk = ro.get("backend").map(compact_wire).unwrap_or_default();
                            let rs = ro.get("reason").map(compact_wire).unwrap_or_default();
                            let _ = writeln!(out, "   - backend `{bk}`: {rs}");
                        }
                    }
                }
                if let Some(WireJson::Obj(cs)) = dmap.get("certificate_summaries") {
                    for (k, v) in cs {
                        let _ = writeln!(out, "   - certificate `{k}`: {}", format_wire_summary(v));
                    }
                }
                if let Some(WireJson::Str(cav)) = dmap.get("caveat")
                    && !cav.is_empty()
                {
                    let _ = writeln!(out, "   - caveat: {}", demangle_internal_names_in_text(cav));
                }
            }
            "explain_reevaluation" => {
                let rv = dmap
                    .get("reevaluation_verified")
                    .map(compact_wire)
                    .unwrap_or_default();
                let sv = dmap
                    .get("stored_verdict")
                    .map(compact_wire)
                    .unwrap_or_default();
                let cc = dmap
                    .get("candidate_count")
                    .map(compact_wire)
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "\n4. Re-evaluation & Verification (verified={rv}, stored_verdict={sv}, candidates={cc}):"
                );
                if let Some(re) = dmap.get("reevaluation") {
                    render_reevaluation_human(out, re);
                }
            }
            _ => {}
        }
    }
    render_candidates_section(out, &env.candidates);
    render_missing_slots_section(out, &env.missing_slots);
    render_next_actions_section(out, &env.next_actions);
    if let Some(ps) = &env.proof_scope {
        let backends: Vec<&str> = ps.backends_used.iter().map(|b| b.as_str()).collect();
        let _ = writeln!(
            out,
            "\nScope: {} | backends=[{}] | freshness={} | bounded={} | verified={}",
            ps.scope_kind.as_str(),
            backends.join(", "),
            ps.source_freshness.as_str(),
            ps.bounded,
            ps.reevaluation_verified
        );
    }
    if let (Some(er), Some(h)) = (&env.evidence_ref, &env.handle) {
        let _ = writeln!(out, "Evidence: {er} (handle={h})");
    }
    render_full_evidence_section(out, full_evidence);
    out.trim_end().to_owned()
}

fn render_reevaluation_human(out: &mut String, re: &WireJson) {
    match re {
        WireJson::Obj(rmap) if !rmap.is_empty() => {
            for (k, v) in rmap {
                let _ = writeln!(
                    out,
                    "   - {}: {}",
                    demangle_internal_names_in_text(k),
                    format_wire_summary(v)
                );
            }
        }
        other => {
            let _ = writeln!(out, "   - reevaluation: {}", format_wire_summary(other));
        }
    }
}
