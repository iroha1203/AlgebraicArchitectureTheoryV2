#!/bin/sh
# Verify all bundled ArchSig 0.6.1 SKILL assets (UC-1..UC-12, profile-production-hardening, negative contracts, and all 7 SKILLs)
# against a real archsig 0.6.1 binary in an isolated working directory.
# Usage: sh _shared/scripts/verify-assets.sh /absolute/path/to/archsig /absolute/path/to/isolated-work-dir
# POSIX sh + awk + grep only; no Python or jq dependency.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: sh verify-assets.sh CLI_PATH ISOLATED_WORK_DIR" >&2
    exit 64
fi

cli=$1
work=$2
script_dir=$(CDPATH= cd -P -- "$(dirname -- "$0")" && pwd -P)
shared_dir=$(CDPATH= cd -P -- "$script_dir/.." && pwd -P)
skills_dir=$(CDPATH= cd -P -- "$shared_dir/.." && pwd -P)
assets="$shared_dir/assets"

if [ -z "$work" ] || [ "$work" = "/" ]; then
    echo "unsafe work directory rejected: $work" >&2
    exit 64
fi
if [ -e "$work" ] && [ ! -d "$work" ]; then
    echo "unsafe work path (not a directory) rejected: $work" >&2
    exit 64
fi

resolve_candidate_real() {
    cand=$1
    while [ "$cand" != "/" ] && [ "${cand%/}" != "$cand" ]; do
        cand=${cand%/}
    done
    if [ -d "$cand" ]; then
        CDPATH= cd -P -- "$cand" && pwd -P
        return 0
    fi
    probe=$cand
    tail=""
    while [ ! -d "$probe" ]; do
        if [ -e "$probe" ]; then
            return 1
        fi
        base=$(basename -- "$probe")
        parent=$(dirname -- "$probe")
        if [ "$probe" = "$parent" ]; then
            break
        fi
        tail="/$base$tail"
        probe=$parent
    done
    base_real=$(CDPATH= cd -P -- "$probe" && pwd -P) || return 1
    if [ "$base_real" = "/" ]; then
        printf '%s\n' "$tail"
    else
        printf '%s%s\n' "$base_real" "$tail"
    fi
}

check_safe_work() {
    cand_real=$1
    [ -z "$cand_real" ] && return 1
    case "$cand_real" in
        /|"$skills_dir"|"$skills_dir"/*) return 1 ;;
    esac
    case "$skills_dir" in
        "$cand_real"/*) return 1 ;;
    esac
    if [ -n "${HOME:-}" ] && [ -d "$HOME" ]; then
        home_dir=$(CDPATH= cd -P -- "$HOME" && pwd -P)
        [ "$cand_real" = "$home_dir" ] && return 1
    fi
    return 0
}

work_real=$(resolve_candidate_real "$work" || true)
if ! check_safe_work "$work_real"; then
    echo "unsafe work directory rejected: $work (resolved: $work_real)" >&2
    exit 64
fi

mkdir -p "$work_real"
work=$(CDPATH= cd -P -- "$work_real" && pwd -P)
if ! check_safe_work "$work"; then
    echo "unsafe work directory rejected: $work" >&2
    exit 64
fi

case "$cli" in
    /*) ;;
    */*) cli="$(CDPATH= cd -P -- "$(dirname -- "$cli")" && pwd -P)/$(basename -- "$cli")" ;;
    *)
        resolved_cli=$(command -v "$cli" 2>/dev/null || true)
        if [ -n "$resolved_cli" ]; then
            cli=$resolved_cli
        fi
        ;;
esac

if [ ! -x "$cli" ]; then
    echo "FAIL [cli]: executable not found at $cli" >&2
    exit 64
fi

pass_count=0

run_expect() {
    name=$1
    expected_rc=$2
    cwd_dir=$3
    out_file="$work/$name.stdout"
    err_file="$work/$name.stderr"
    shift 3
    set +e
    (cd "$cwd_dir" && "$@" >"$out_file" 2>"$err_file")
    actual_rc=$?
    set -e
    if [ "$actual_rc" -ne "$expected_rc" ]; then
        echo "FAIL [$name]: expected exit $expected_rc, got $actual_rc" >&2
        echo "--- stdout ---" >&2
        cat "$out_file" >&2
        echo "--- stderr ---" >&2
        cat "$err_file" >&2
        exit 1
    fi
}

assert_contains() {
    name=$1
    needle=$2
    out_file="$work/$name.stdout"
    if ! grep -F -- "$needle" "$out_file" >/dev/null 2>&1; then
        echo "FAIL [$name]: output missing expected substring: $needle" >&2
        cat "$out_file" >&2
        exit 1
    fi
}

assert_files_equal() {
    name=$1
    f1=$2
    f2=$3
    if ! cmp -s "$f1" "$f2"; then
        echo "FAIL [$name]: files differ ($f1 vs $f2)" >&2
        exit 1
    fi
}

extract_handle() {
    out_file=$1
    awk '
        {
            if (match($0, /"handle":"[^"]+"/)) {
                s = substr($0, RSTART + 10, RLENGTH - 11)
                print s
                exit 0
            }
        }
    ' "$out_file"
}

pass_case() {
    pass_count=$((pass_count + 1))
    echo "PASS [$1]"
}

copy_case() {
    case_dir=$1
    dst="$work/$case_dir"
    rm -rf "$dst"
    cp -R "$assets/$case_dir" "$dst"
}

# 0. CLI info & schema format checks
run_expect "version" 0 "$work" "$cli" version
assert_contains "version" '"format":"archsig.response/1"'
assert_contains "version" '"semantics":"archsig/0.6.0"'
assert_contains "version" '"version":"0.6.1"'
pass_case "version"

run_expect "help" 0 "$work" "$cli" help
assert_contains "help" '"verdict":"established"'
assert_contains "help" 'plan-obs'
pass_case "help"

for uc in \
    uc1-basic-rules \
    uc2-partial-safety-closed \
    uc3-solve-optimize-future \
    uc4-freshness-diff-replace \
    uc5-triage-conflicts \
    uc6-compose-migrate \
    uc7-multilang-aliases \
    uc8-tla-bridge \
    uc9-plan-obs-trace-int \
    uc10-layered-architecture \
    uc11-coupled-borromean-repair \
    uc12-cross-domain-hardening
do
    copy_case "$uc"
    run_expect "${uc}_fmt_check" 0 "$work/$uc" "$cli" fmt --check
    assert_contains "${uc}_fmt_check" '"verdict":"established"'
    pass_case "${uc}_fmt_check"
done

# UC-1: record -> lock -> verify -> -H -> refuted with 1-based locations -> not_applicable
ws="$work/uc1-basic-rules"
run_expect "uc1_base" 0 "$ws" "$cli" verify --snapshot v_base
assert_contains "uc1_base" '"verdict":"established"'
assert_contains "uc1_base" 'not_applicable'
run_expect "uc1_rec_ok" 0 "$ws" "$cli" record \
    --map maps/billing.archmap --snapshot v1 \
    --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 \
    --subject inv_ok:Invoice \
    --set status=InvoiceStatus.Confirmed --set subtotal=1000 --set discount=200 --set discount_cap=300 --set total=800
test -f "$ws/archsig.lock"
run_expect "uc1_ver_ok" 0 "$ws" "$cli" verify --snapshot v1
assert_contains "uc1_ver_ok" '"verdict":"established"'
run_expect "uc1_human" 0 "$ws" "$cli" verify --snapshot v1 -H
assert_contains "uc1_human" '[ESTABLISHED] verify'
run_expect "uc1_rec_bad" 0 "$ws" "$cli" record \
    --map maps/billing.archmap --snapshot v2 --extends v1 \
    --origin sa_bad --mode observed --via static_analysis --at src/invoice.rs:2-2 \
    --subject inv_bad:Invoice \
    --set status=InvoiceStatus.Confirmed --set subtotal=1000 --set discount=300 --set discount_cap=200 --set total=700
run_expect "uc1_ver_bad" 1 "$ws" "$cli" verify --snapshot v2
assert_contains "uc1_ver_bad" '"verdict":"refuted"'
assert_contains "uc1_ver_bad" '"path":"src/invoice.rs"'
run_expect "uc1_ver_max_viol" 1 "$ws" "$cli" verify --snapshot v2 --max-violations 1
assert_contains "uc1_ver_max_viol" '"verdict":"refuted"'
run_expect "uc1_ver_all_viol" 1 "$ws" "$cli" verify --snapshot v2 --all-violations
assert_contains "uc1_ver_all_viol" '"verdict":"refuted"'
pass_case "uc1"

# UC-2: missing -> plan-obs --from, partial conflict, --all-words, --closed-scope
ws="$work/uc2-partial-safety-closed"
run_expect "uc2_miss" 2 "$ws" "$cli" verify --snapshot v_miss --target NodeRules.eq_xy
assert_contains "uc2_miss" '"verdict":"undetermined"'
assert_contains "uc2_miss" '"field":"y"'
assert_contains "uc2_miss" 'plan-obs'
h_miss=$(extract_handle "$work/uc2_miss.stdout")
run_expect "uc2_plan_from" 0 "$ws" "$cli" plan-obs --from "$h_miss"
assert_contains "uc2_plan_from" '"field":"y"'
run_expect "uc2_part" 2 "$ws" "$cli" verify --snapshot v_part --target NodeRules.check_xy
assert_contains "uc2_part" '"verdict":"undetermined"'
run_expect "uc2_all_words" 1 "$ws" "$cli" verify --snapshot v_safe --all-words --entity NodeSchema.Node --param-val d=1 --target NodeRules.k_ok
assert_contains "uc2_all_words" '"verdict":"refuted"'
run_expect "uc2_closed_scope" 0 "$ws" "$cli" verify --snapshot v_safe --closed-scope --target NodeRules.eq_xy --expose NodeRules.api --change NodeRules.adj
assert_contains "uc2_closed_scope" '"verdict":"established"'
pass_case "uc2"

# UC-3: solve -> show -> verify --on -> diagnose unsat -> optimize -> future-req
ws="$work/uc3-solve-optimize-future"
run_expect "uc3_solve" 0 "$ws" "$cli" solve --change Rules.fix_pair --snapshot v0
assert_contains "uc3_solve" '"verdict":"established"'
h_slv=$(extract_handle "$work/uc3_solve.stdout")
run_expect "uc3_show" 0 "$ws" "$cli" show "${h_slv}#0"
assert_contains "uc3_show" '"verdict":"established"'
run_expect "uc3_explain" 0 "$ws" "$cli" explain "${h_slv}#0"
assert_contains "uc3_explain" '"verdict":"established"'
run_expect "uc3_ver_on" 0 "$ws" "$cli" verify --on "${h_slv}#0"
assert_contains "uc3_ver_on" '"verdict":"established"'
run_expect "uc3_why_not" 1 "$ws" "$cli" solve --change Rules.fix_pair --snapshot v0 --target Rules.sum_eq --why-not x1.a=1,x1.b=1
assert_contains "uc3_why_not" '"verdict":"refuted"'
run_expect "uc3_unsat" 1 "$ws" "$cli" solve --change Rules.unsat_chg --snapshot v0 --diagnose
assert_contains "uc3_unsat" '"verdict":"refuted"'
run_expect "uc3_optimize" 0 "$ws" "$cli" solve --change Rules.fix_pair --snapshot v0 --target Rules.sum_eq --optimize scope,cost
assert_contains "uc3_optimize" '"verdict":"established"'
run_expect "uc3_future_req" 0 "$ws" "$cli" solve --change Rules.fix_pair --snapshot v0 --target Rules.sum_eq --future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules
assert_contains "uc3_future_req" '"verdict":"established"'
pass_case "uc3"

# UC-4: lock -> line shift detection -> non-overwrite -> lock --relocate -> diff --impact / v0 v1 -> internal-replace
ws="$work/uc4-freshness-diff-replace"
run_expect "uc4_lock" 0 "$ws" "$cli" lock
run_expect "uc4_diff_snaps" 0 "$ws" "$cli" diff v0 v1 --target BeforeLaw.sum_eq --snf-reuse
assert_contains "uc4_diff_snaps" '"verdict":"established"'
cp "$ws/archsig.lock" "$work/uc4.lock.before"
printf '// shifted header\n// second header\npub fn pair_vals() -> (i64, i64) { (2, 2) }\npub fn footer() {}\n' >"$ws/src/pair.rs"
run_expect "uc4_status_shifted" 1 "$ws" "$cli" status --freshness
assert_contains "uc4_status_shifted" 'line_shifted'
run_expect "uc4_lock_no_clobber" 1 "$ws" "$cli" lock
assert_files_equal "uc4_lock_preserved" "$ws/archsig.lock" "$work/uc4.lock.before"
run_expect "uc4_diff_impact" 0 "$ws" "$cli" diff --impact --changed src/pair.rs
assert_contains "uc4_diff_impact" 'impacted_law_decl'
assert_contains "uc4_diff_impact" 'BeforeLaw.sum_eq'
run_expect "uc4_relocate" 0 "$ws" "$cli" lock --relocate
run_expect "uc4_status_fresh" 0 "$ws" "$cli" status --freshness
run_expect "uc4_internal_replace" 0 "$ws" "$cli" compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw --snapshot v1
assert_contains "uc4_internal_replace" '"verdict":"established"'
run_expect "uc4_internal_replace_broken" 1 "$ws" "$cli" compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLawBroken --snapshot v1
assert_contains "uc4_internal_replace_broken" '"verdict":"refuted"'
printf '// shifted header\n// second header\npub fn pair_vals() -> (i64, i64) { (2, 1) }\npub fn footer() { /* changed */ }\n' >"$ws/src/pair.rs"
run_expect "uc4_status_stale_both" 1 "$ws" "$cli" status --freshness
assert_contains "uc4_status_stale_both" 'stale_content'
run_expect "uc4_rehash_o0" 0 "$ws" "$cli" lock --rehash --anchor "src/pair.rs:3-3"
run_expect "uc4_status_still_stale_o1" 1 "$ws" "$cli" status --freshness
assert_contains "uc4_status_still_stale_o1" 'stale_content'
run_expect "uc4_rehash_o1" 0 "$ws" "$cli" lock --rehash --anchor "src/pair.rs:4-4"
run_expect "uc4_status_fresh_rehash" 0 "$ws" "$cli" status --freshness
assert_contains "uc4_status_fresh_rehash" '"verdict":"established"'
pass_case "uc4"

# UC-5: candidate triage -> resolve in v2 -> diff v1 v2
ws="$work/uc5-triage-conflicts"
run_expect "uc5_rec_cand" 0 "$ws" "$cli" record \
    --map maps/cfg.archmap --snapshot v1 \
    --candidate --origin o_llm --mode proposed --via llm_candidate \
    --at src/cfg.rs:2-2 --note "llm inferred discount" \
    --set o1.discount=10
run_expect "uc5_triage" 1 "$ws" "$cli" triage --snapshot v1
assert_contains "uc5_triage" '"verdict":"refuted"'
assert_contains "uc5_triage" 'high_llm_candidate'
assert_contains "uc5_triage" '"path":"src/cfg.rs"'
run_expect "uc5_rm_cand" 0 "$ws" "$cli" record --map maps/cfg.archmap --snapshot v1 --origin o_sa --remove candidate o1.discount
run_expect "uc5_rec_v2" 0 "$ws" "$cli" record --map maps/cfg.archmap --snapshot v2 --extends v1 --origin o_sa --set o1.discount=10
run_expect "uc5_diff" 0 "$ws" "$cli" diff v1 v2 --target CfgRules.balance_ok
assert_contains "uc5_diff" '"verdict":"established"'
pass_case "uc5"

# UC-6: compose --assemble / --visibility / --migrate / --merge
ws="$work/uc6-compose-migrate"
run_expect "uc6_assemble" 0 "$ws" "$cli" compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid
assert_contains "uc6_assemble" '"verdict":"established"'
run_expect "uc6_visibility" 0 "$ws" "$cli" compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv --snapshot v_inv
assert_contains "uc6_visibility" '"verdict":"established"'
run_expect "uc6_migrate" 0 "$ws" "$cli" compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2 --snapshots v_inv
assert_contains "uc6_migrate" '"verdict":"established"'
run_expect "uc6_solve_a" 0 "$ws" "$cli" solve --change OrgRules.chg_inv --target OrgRules.pos_total --snapshot v_low
h6a=$(extract_handle "$work/uc6_solve_a.stdout")
run_expect "uc6_solve_b" 0 "$ws" "$cli" solve --change OrgRules.chg_shadow --target OrgRules.pos_shadow --snapshot v_low
h6b=$(extract_handle "$work/uc6_solve_b.stdout")
if [ -z "$h6a" ] || [ -z "$h6b" ] || [ "$h6a" = "$h6b" ]; then
    echo "FAIL [uc6_merge_distinct_handles]: expected non-empty distinct handles (h6a='$h6a', h6b='$h6b')" >&2
    exit 1
fi
run_expect "uc6_merge" 0 "$ws" "$cli" compose --merge "${h6a}#0" "${h6b}#0"
assert_contains "uc6_merge" '"verdict":"established"'
pass_case "uc6"

# UC-7: multilang invariance + triage --aliases
ws="$work/uc7-multilang-aliases"
run_expect "uc7_go" 0 "$ws" "$cli" verify --snapshot v_go
run_expect "uc7_ts" 0 "$ws" "$cli" verify --snapshot v_ts
run_expect "uc7_rs" 0 "$ws" "$cli" verify --snapshot v_rs
assert_contains "uc7_go" '"verdict":"established"'
assert_contains "uc7_ts" '"verdict":"established"'
assert_contains "uc7_rs" '"verdict":"established"'
run_expect "uc7_aliases" 1 "$ws" "$cli" triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias
assert_contains "uc7_aliases" '"verdict":"refuted"'
pass_case "uc7"

# UC-8: guarded verify --all-words -> tla export -> tla ingest (ce + pass with bounded=true)
ws="$work/uc8-tla-bridge"
run_expect "uc8_guarded" 2 "$ws" "$cli" verify --snapshot v0 --target SafeRules.safe_cap --all-words --entity ClaimSchema.Acct
assert_contains "uc8_guarded" 'guarded_operation_requires_model_check'
run_expect "uc8_export" 0 "$ws" "$cli" tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out --overwrite
test -f "$ws/tla_out/tla-mapping.json"
run_expect "uc8_ingest_ce" 1 "$ws" "$cli" tla ingest --mapping tla_out/tla-mapping.json --tlc-log tlc-ce.log --map maps/claim.archmap --snapshot tla_ce --record-entity ClaimSchema.TlcCheckRecord
assert_contains "uc8_ingest_ce" '"verdict":"refuted"'
run_expect "uc8_verify_ce" 1 "$ws" "$cli" verify --snapshot tla_ce --target SafeRules.safe_cap
run_expect "uc8_ingest_pass" 0 "$ws" "$cli" tla ingest --mapping tla_out/tla-mapping.json --tlc-log tlc-pass.log --map maps/claim.archmap --snapshot tla_pass --record-entity ClaimSchema.TlcCheckRecord
assert_contains "uc8_ingest_pass" '"verdict":"established"'
assert_contains "uc8_ingest_pass" '"bounded":true'
pass_case "uc8"

# UC-9: plan-obs --interpretation --adaptive, N-12 empty fiber, --from-trace, Z integer prime-power obstruction
ws="$work/uc9-plan-obs-trace-int"
run_expect "uc9_interp" 1 "$ws" "$cli" plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive
assert_contains "uc9_interp" 'minimal_observation_set'
run_expect "uc9_empty_fiber" 2 "$ws" "$cli" plan-obs --interpretation empty_interp --target IntR.tax_bounded
assert_contains "uc9_empty_fiber" 'empty_interpretation_fiber'
assert_contains "uc9_empty_fiber" '"vacuously_true_empty_fiber":true'
run_expect "uc9_trace" 0 "$ws" "$cli" plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality
assert_contains "uc9_trace" '"verdict":"established"'
run_expect "uc9_int_obstruction" 1 "$ws" "$cli" solve --change CellZR.fix_z --target CellZR.odd_z --snapshot s_base
assert_contains "uc9_int_obstruction" '"verdict":"refuted"'
pass_case "uc9"

# UC-10: Ref<System>, Owned<Module, self>, arrow Dependency, Set<T>, Map<Layer, Z>, v2 extends v1, contextual keywords
ws="$work/uc10-layered-architecture"
run_expect "uc10_v1_pass" 0 "$ws" "$cli" verify --snapshot v1
assert_contains "uc10_v1_pass" '"verdict":"established"'
run_expect "uc10_v2_bad_edge" 1 "$ws" "$cli" verify --snapshot v2_bad_edge
assert_contains "uc10_v2_bad_edge" '"verdict":"refuted"'
assert_contains "uc10_v2_bad_edge" 'LayerRules.layered_integrity'
run_expect "uc10_v3_solve" 0 "$ws" "$cli" solve --change LayerRules.bump_limit --snapshot v3_limit_over
assert_contains "uc10_v3_solve" '"verdict":"established"'
pass_case "uc10"

# UC-11: coupled-constraint non-regression repair (--why-not -> solve -> verify --on), 3-PR Borromean merge + --law-module, Z impossibility + --rational-relax
ws="$work/uc11-coupled-borromean-repair"
run_expect "uc11_lock" 0 "$ws" "$cli" lock
run_expect "uc11_ver_bug" 1 "$ws" "$cli" verify --snapshot v1_bug --law-module TimeoutPolicy
assert_contains "uc11_ver_bug" '"verdict":"refuted"'
assert_contains "uc11_ver_bug" 'TimeoutPolicy.deadline_budget'
assert_contains "uc11_ver_bug" 'TimeoutPolicy.db_pool_band'
run_expect "uc11_why_not" 1 "$ws" "$cli" solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy --why-not t1.auth_ms=210,t1.db_ms=40
assert_contains "uc11_why_not" 'why_not_invariant_violated'
assert_contains "uc11_why_not" 'TimeoutPolicy.auth_sla_cap'
run_expect "uc11_solve" 0 "$ws" "$cli" solve --change TimeoutPolicy.retune_timeouts --snapshot v1_bug --law-module TimeoutPolicy
assert_contains "uc11_solve" '"verdict":"established"'
h11_sol=$(extract_handle "$work/uc11_solve.stdout")
run_expect "uc11_ver_on" 0 "$ws" "$cli" verify --on "${h11_sol}#0" --law-module TimeoutPolicy
assert_contains "uc11_ver_on" '"verdict":"established"'
run_expect "uc11_pr1" 0 "$ws" "$cli" solve --change PoolBudgetPolicy.pr1_scale_api --snapshot v1_bug --law-module PoolBudgetPolicy
h11_p1=$(extract_handle "$work/uc11_pr1.stdout")
run_expect "uc11_pr2" 0 "$ws" "$cli" solve --change PoolBudgetPolicy.pr2_scale_worker --snapshot v1_bug --law-module PoolBudgetPolicy
h11_p2=$(extract_handle "$work/uc11_pr2.stdout")
run_expect "uc11_pr3" 0 "$ws" "$cli" solve --change PoolBudgetPolicy.pr3_scale_batch --snapshot v1_bug --law-module PoolBudgetPolicy
h11_p3=$(extract_handle "$work/uc11_pr3.stdout")
run_expect "uc11_merge_2way" 0 "$ws" "$cli" compose --merge "${h11_p1}#0" "${h11_p2}#0" --law-module PoolBudgetPolicy
assert_contains "uc11_merge_2way" '"verdict":"established"'
run_expect "uc11_merge_3way_refuted" 1 "$ws" "$cli" compose --merge "${h11_p1}#0" "${h11_p2}#0" "${h11_p3}#0" --law-module PoolBudgetPolicy
assert_contains "uc11_merge_3way_refuted" 'merged_invariant_violated'
run_expect "uc11_merge_3way_scoped" 0 "$ws" "$cli" compose --merge "${h11_p1}#0" "${h11_p2}#0" "${h11_p3}#0" --law-module PoolFloorsOnly
assert_contains "uc11_merge_3way_scoped" '"verdict":"established"'
run_expect "uc11_shard_unsat" 1 "$ws" "$cli" solve --change ShardPolicy.rebalance_shards --snapshot v1_bug --law-module ShardPolicy --diagnose --rational-relax
assert_contains "uc11_shard_unsat" 'integer_prime_power_unsolvable'
assert_contains "uc11_shard_unsat" 'rational_relaxation_comparison'
pass_case "uc11"

# UC-12: cross-domain (Terraform + K8s YAML + TS) hardening, coverage blind spots, diff-scoped QA compression, and cross-origin overwrite guard
ws="$work/uc12-cross-domain-hardening"
run_expect "uc12_lock" 0 "$ws" "$cli" lock
run_expect "uc12_dev_refuted" 1 "$ws" "$cli" verify --snapshot v1_dev_defaults
assert_contains "uc12_dev_refuted" 'infra/storage.tf'
assert_contains "uc12_dev_refuted" 'deploy/app.yaml'
assert_contains "uc12_dev_refuted" 'src/session.ts'
run_expect "uc12_hardened_ok" 0 "$ws" "$cli" verify --snapshot v2_hardened
assert_contains "uc12_hardened_ok" '"verdict":"established"'
run_expect "uc12_coverage" 1 "$ws" "$cli" plan-obs --coverage --snapshot v2_hardened --expose HardeningLaw.session_surface
assert_contains "uc12_coverage" 'fiber_unseparated'
run_expect "uc12_diff_impact" 0 "$ws" "$cli" diff --impact --changed src/session.ts
h12_dif=$(extract_handle "$work/uc12_diff_impact.stdout")
run_expect "uc12_qa_from_diff" 0 "$ws" "$cli" plan-obs --test-cases --from-diff "$h12_dif" --snapshot v2_hardened
assert_contains "uc12_qa_from_diff" '"verdict":"established"'
assert_contains "uc12_qa_from_diff" 'HardeningLaw.session_cookie_hardened'
run_expect "uc12_origin_guard" 65 "$ws" "$cli" record --map maps/hardening.archmap --snapshot v2_hardened --origin llm_guess --mode observed --via llm_candidate --at src/session.ts:1-6 --subject web_sess:WebSession --set cookie_secure=false
assert_contains "uc12_origin_guard" 'cross_origin_overwrite_blocked'
pass_case "uc12"

# Separated --root / --dir workspace: init -> batch record -> lock -> status -> verify -> tla export/ingest (bound exceeded & pass)
sep_repo="$work/sep-repo"
sep_ws="$work/sep-ws"
rm -rf "$sep_repo" "$sep_ws"
mkdir -p "$sep_repo/src" "$sep_ws"
printf 'pub fn inc_acct(bal: i64) -> i64 { bal + 1 }\n' >"$sep_repo/src/acct.rs"
run_expect "sep_init" 0 "$work" "$cli" init --name SepClaim --root "$sep_repo" --dir "$sep_ws"
cp "$assets/uc8-tla-bridge/schemas/claim.atoms" "$sep_ws/schemas/claim.atoms"
cp "$assets/uc8-tla-bridge/laws/claim.law" "$sep_ws/laws/claim.law"
cat >"$sep_ws/archsig.workspace" <<'EOF'
workspace SepClaim {
  root "../sep-repo";
  schemas ["schemas/claim.atoms"];
  laws ["laws/claim.law"];
  maps ["maps/claim.archmap"];
}
EOF
cat >"$sep_ws/maps/claim.archmap" <<'EOF'
archmap ClaimMap using ClaimSchema {
  origin sa0 observed via static_analysis @ "src/acct.rs:1-1";

  snapshot s0 by sa0 {
    subject a0: Acct {
      bal = 2;
      open = true;
    }
  }
}
EOF
printf '{"origin":"sa_batch","mode":"observed","via":"static_analysis","at":"src/acct.rs:1-1","snapshot":"s0","subject":"a1:Acct","set":{"bal":3,"open":true}}\n' >"$work/sep-batch.jsonl"
if ! "$cli" record --workspace "$sep_ws/archsig.workspace" --root "$sep_repo" --map "$sep_ws/maps/claim.archmap" --batch "$work/sep-batch.jsonl" >"$work/sep_batch.stdout" 2>"$work/sep_batch.stderr"; then
    echo "FAIL [sep_batch]: record --batch failed" >&2
    cat "$work/sep_batch.stdout" "$work/sep_batch.stderr" >&2
    exit 1
fi
grep -F '"verdict":"established"' "$work/sep_batch.stdout" >/dev/null || { echo "FAIL [sep_batch]: unexpected output" >&2; cat "$work/sep_batch.stdout" >&2; exit 1; }
run_expect "sep_fmt_check" 0 "$sep_ws" "$cli" fmt --workspace "$sep_ws/archsig.workspace" --check
run_expect "sep_lock" 0 "$sep_ws" "$cli" lock --workspace "$sep_ws/archsig.workspace" --root "$sep_repo"
run_expect "sep_status_fresh" 0 "$sep_ws" "$cli" status --workspace "$sep_ws/archsig.workspace" --root "$sep_repo" --freshness
run_expect "sep_verify" 0 "$sep_ws" "$cli" verify --workspace "$sep_ws/archsig.workspace" --root "$sep_repo" --snapshot s0
assert_contains "sep_verify" '"verdict":"established"'
run_expect "sep_tla_export" 0 "$sep_ws" "$cli" tla export --workspace "$sep_ws/archsig.workspace" --root "$sep_repo" --snapshot s0 --subject a1 --law-module SafeRules --bound bal=0..12 --param inc.d=1..3 --create-parents --out "$sep_ws/.archsig/tla"
cat >"$sep_ws/.archsig/tla/tlc-bound.log" <<'EOF'
TLC2 Version 2.18 of Day Month 20??
Parsing file SafeRules_s0.tla
Running breadth-first search Model-Checking with fp 11 and seed 1
Error: Invariant TypeOK is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ bal = 10
/\ open = TRUE

State 2: <Action_inc line 20, col 1 to line 23, col 30 of module SafeRules_s0>
/\ bal = 13
/\ open = TRUE
12 states generated, 8 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-01-01 00:00:00)
EOF
run_expect "sep_tla_ingest_bound" 2 "$sep_ws" "$cli" tla ingest --workspace "$sep_ws/archsig.workspace" --root "$sep_repo" --mapping "$sep_ws/.archsig/tla/tla-mapping.json" --tlc-log "$sep_ws/.archsig/tla/tlc-bound.log" --map "$sep_ws/maps/claim.archmap" --snapshot tlc_bound --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_bound_rec
assert_contains "sep_tla_ingest_bound" 'tla_bound_exceeded'
sed 's/SafeRules_v0/SafeRules_s0/g' "$assets/uc8-tla-bridge/tlc-pass.log" >"$sep_ws/.archsig/tla/tlc-pass.log"
run_expect "sep_tla_ingest_pass" 0 "$sep_ws" "$cli" tla ingest --workspace "$sep_ws/archsig.workspace" --root "$sep_repo" --mapping "$sep_ws/.archsig/tla/tla-mapping.json" --tlc-log "$sep_ws/.archsig/tla/tlc-pass.log" --map "$sep_ws/maps/claim.archmap" --snapshot tlc_pass --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_pass_rec
assert_contains "sep_tla_ingest_pass" '"verdict":"established"'
pass_case "separated_root_tla_bound"

# Negative contracts (N-1, N-2, N-3, N-7 --locked non-mutation) & parallel determinism (--jobs 1 vs --jobs 4)
neg_dir="$work/negatives"
rm -rf "$neg_dir"
cp -R "$assets/negatives" "$neg_dir"

run_expect "neg_n1_json" 65 "$work/uc1-basic-rules" "$cli" verify \
    --schema "$neg_dir/invalid-json-input.atoms" --law "$work/uc1-basic-rules/laws/billing.law" --map "$work/uc1-basic-rules/maps/billing.archmap"
assert_contains "neg_n1_json" '"verdict":"invalid"'
pass_case "neg_n1"

run_expect "neg_n2_legacy_law" 65 "$work/uc1-basic-rules" "$cli" verify \
    --schema "$work/uc1-basic-rules/schemas/billing.atoms" --law "$neg_dir/legacy-invalid.law" --map "$work/uc1-basic-rules/maps/billing.archmap"
assert_contains "neg_n2_legacy_law" '"verdict":"invalid"'
pass_case "neg_n2"

run_expect "neg_n3_conclusion_injection" 65 "$work/uc1-basic-rules" "$cli" status \
    --schema "$neg_dir/conclusion-injection.atoms" --law "$work/uc1-basic-rules/laws/billing.law" --map "$work/uc1-basic-rules/maps/billing.archmap"
assert_contains "neg_n3_conclusion_injection" 'conclusion_injection'
pass_case "neg_n3"

ws_n7="$work/uc4-freshness-diff-replace"
cp "$ws_n7/archsig.lock" "$work/uc4.lock.pinned"
printf '// drifted\n' >"$ws_n7/src/pair.rs"
run_expect "neg_n7_locked" 65 "$ws_n7" "$cli" verify --locked --snapshot v1
assert_contains "neg_n7_locked" 'lock_stale'
assert_files_equal "neg_n7_lock_unmodified" "$ws_n7/archsig.lock" "$work/uc4.lock.pinned"
pass_case "neg_n7"

run_expect "neg_usage_conflict_64" 64 "$ws_n7" "$cli" lock --relocate --anchor "src/pair.rs:3-3"
assert_contains "neg_usage_conflict_64" 'conflicting_flags'
pass_case "neg_usage_64"

# Pure POSIX awk Markdown relative-link verification across all 7 SKILLs, skill references, and _shared/references/*.md
link_err=0
skill_names="archsig-observe archsig-spec-check archsig-diff-check archsig-design-explore archsig-test-design archsig-visualize archsig-help"
md_files=""
for sname in $skill_names; do
    if [ ! -f "$skills_dir/$sname/SKILL.md" ]; then
        echo "FAIL [skill_layout]: missing $skills_dir/$sname/SKILL.md" >&2
        link_err=1
    else
        md_files="$md_files $skills_dir/$sname/SKILL.md"
    fi
    if [ ! -f "$skills_dir/$sname/agents/openai.yaml" ]; then
        echo "FAIL [skill_layout]: missing $skills_dir/$sname/agents/openai.yaml" >&2
        link_err=1
    fi
    if [ -d "$skills_dir/$sname/references" ]; then
        for ref_md in "$skills_dir/$sname/references"/*.md; do
            [ -f "$ref_md" ] && md_files="$md_files $ref_md"
        done
    fi
done
for md in $md_files "$shared_dir"/references/*.md; do
    md_dir=$(dirname -- "$md")
    links=$(awk '
        {
            s = $0
            while (match(s, /\[[^]]+\]\([^)# \t]+(#[^)]*)?\)/)) {
                tok = substr(s, RSTART, RLENGTH)
                sub(/^\[[^]]+\]\(/, "", tok)
                sub(/\)$/, "", tok)
                sub(/#.*$/, "", tok)
                if (tok != "" && tok !~ /^(https?:|mailto:)/) {
                    print tok
                }
                s = substr(s, RSTART + RLENGTH)
            }
        }
    ' "$md")
    for rel in $links; do
        if [ ! -e "$md_dir/$rel" ]; then
            echo "FAIL [md_links]: broken relative link in $md -> $rel" >&2
            link_err=1
        fi
    done
done
[ "$link_err" -eq 0 ] || exit 1
pass_case "md_relative_links"

ws_det="$work/uc1-basic-rules"
run_expect "det_jobs1" 1 "$ws_det" "$cli" verify --snapshot v2 --jobs 1 --no-cache
run_expect "det_jobs4" 1 "$ws_det" "$cli" verify --snapshot v2 --jobs 4 --no-cache
assert_files_equal "parallel_determinism_j1_j4" "$work/det_jobs1.stdout" "$work/det_jobs4.stdout"
pass_case "determinism_jobs"

# Smoke-test Law-driven QA test design (`--test-cases` JSON + `-H` Markdown table & `--coverage`) on uc1
run_expect "uc1_test_cases_json" 0 "$ws_det" "$cli" plan-obs --test-cases --snapshot v1 --no-cache
assert_contains "uc1_test_cases_json" '"verdict":"established"'
assert_contains "uc1_test_cases_json" '"kind":"test_case"'
run_expect "uc1_test_cases_human" 0 "$ws_det" "$cli" plan-obs --test-cases --snapshot v1 --no-cache -H
assert_contains "uc1_test_cases_human" '| ID | Category | Law | Given | When | Then | Observed Slots | Anchors |'
run_expect "uc1_coverage" 1 "$ws_det" "$cli" plan-obs --coverage --snapshot v1 --no-cache
assert_contains "uc1_coverage" '"coverage_gap"'
pass_case "qa_test_design_smoke"

# Extract and smoke-test the 4 Unified DSL blocks in _shared/references/inputs-and-dsl.md
ws_ref="$work/ref-inputs-and-dsl"
mkdir -p "$ws_ref/schemas" "$ws_ref/laws" "$ws_ref/maps" "$ws_ref/src"
printf 'fn d1() {}\nfn d2() {}\nfn d3() {}\nfn d4() {}\nfn d5() {}\n' >"$ws_ref/src/domain.rs"
printf 'fn a1() {}\nfn a2() {}\nfn a3() {}\nfn a4() {}\nfn a5() {}\n' >"$ws_ref/src/api.rs"
awk -v outdir="$ws_ref" '
    BEGIN { in_blk = 0; idx = 0 }
    /^```archsig[ \t]*$/ {
        in_blk = 1
        idx++
        if (idx == 1) target = outdir "/archsig.workspace"
        else if (idx == 2) target = outdir "/schemas/layered.atoms"
        else if (idx == 3) target = outdir "/laws/layered.law"
        else if (idx == 4) target = outdir "/maps/layered.archmap"
        else target = ""
        next
    }
    /^```[ \t]*$/ && in_blk {
        if (target != "") close(target)
        in_blk = 0
        next
    }
    in_blk && target != "" {
        print > target
    }
    END {
        if (idx != 4) exit 1
    }
' "$shared_dir/references/inputs-and-dsl.md"
run_expect "ref_dsl_fmt_check" 0 "$ws_ref" "$cli" fmt --check
run_expect "ref_dsl_status" 0 "$ws_ref" "$cli" status
run_expect "ref_dsl_verify_v1" 0 "$ws_ref" "$cli" verify --snapshot v1
run_expect "ref_dsl_verify_v2" 0 "$ws_ref" "$cli" verify --snapshot v2
run_expect "ref_dsl_solve" 0 "$ws_ref" "$cli" solve --change ArchitectureRules.reclassify_module --snapshot v1
run_expect "ref_dsl_migrate" 0 "$ws_ref" "$cli" compose --migrate ArchitectureRules.rollout --snapshot v1
if grep -q -- '--max-length' "$shared_dir/references/cli-workflow.md"; then
    echo "FAIL [ref_cli_workflow]: nonexistent --max-length flag found in cli-workflow.md" >&2
    exit 1
fi
pass_case "ref_inputs_and_dsl_smoke"

# Production Hardening Profile starter asset (`--include-optional` advisory warning vs blocking required)
copy_case "profile-production-hardening"
ws_prof="$work/profile-production-hardening"
run_expect "prof_fmt" 0 "$ws_prof" "$cli" fmt --check
run_expect "prof_lock" 0 "$ws_prof" "$cli" lock
run_expect "prof_verify_req" 0 "$ws_prof" "$cli" verify --snapshot v_dev_defaults --locked
assert_contains "prof_verify_req" '"verdict":"established"'
run_expect "prof_verify_opt" 0 "$ws_prof" "$cli" verify --snapshot v_dev_defaults --include-optional --locked
assert_contains "prof_verify_opt" '"verdict":"established"'
assert_contains "prof_verify_opt" '"severity":"warning"'
assert_contains "prof_verify_opt" '"role":"optional"'
pass_case "profile_production_hardening"

echo "ALL CHECKS PASSED ($pass_count cases)"
