#!/bin/sh
# Verify all bundled archsig-observe assets (9 existing + 6 new families) against a real archsig 0.6.0 binary.
# Usage: sh scripts/verify-assets.sh /absolute/path/to/archsig /absolute/path/to/isolated-work-dir
# POSIX sh + awk + grep only; no Python or jq dependency.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: sh verify-assets.sh CLI_PATH ISOLATED_WORK_DIR" >&2
    exit 64
fi

cli=$1
work=$2
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
skill_dir=$(CDPATH= cd -- "$script_dir/.." && pwd)
assets="$skill_dir/assets"
loop_script="$script_dir/run-common-loop.sh"

mkdir -p "$work"
pass_count=0

run_expect() {
    name=$1
    expected_rc=$2
    out_file="$work/$name.stdout.json"
    err_file="$work/$name.stderr.txt"
    shift 2
    set +e
    "$@" >"$out_file" 2>"$err_file"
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
    out_file="$work/$name.stdout.json"
    if ! grep -F -- "$needle" "$out_file" >/dev/null 2>&1; then
        echo "FAIL [$name]: output missing expected substring: $needle" >&2
        cat "$out_file" >&2
        exit 1
    fi
}

# Verify that a specific top-level answer id in archsig.summary/1 has the exact expected top-level status.
# Tracks JSON string literals and brace/bracket nesting so nested fields (e.g. outputs.existence.status)
# and empty outputs can never produce false positives.
assert_answer() {
    name=$1
    ans_id=$2
    expected_status=$3
    out_file="$work/$name.stdout.json"
    if ! awk -v id="$ans_id" -v st="$expected_status" '
        BEGIN { found = 0 }
        {
            start = index($0, "\"answers\":[")
            if (start == 0) next
            s = substr($0, start + 11)
            n = length(s)
            depth = 0
            in_str = 0
            esc = 0
            top = ""
            for (i = 1; i <= n; i++) {
                c = substr(s, i, 1)
                if (in_str) {
                    if (depth == 1) top = top c
                    if (esc) {
                        esc = 0
                    } else if (c == "\\") {
                        esc = 1
                    } else if (c == "\"") {
                        in_str = 0
                    }
                    continue
                }
                if (c == "\"") {
                    in_str = 1
                    if (depth == 1) top = top c
                } else if (c == "{" || c == "[") {
                    depth++
                    if (depth == 1 && c == "{") top = "{"
                } else if (c == "}" || c == "]") {
                    if (depth == 0 && c == "]") break
                    if (depth == 1 && c == "}") {
                        top = top "}"
                        if (index(top, "\"id\":\"" id "\"") > 0 && index(top, "\"status\":\"" st "\"") > 0) {
                            found = 1
                            exit 0
                        }
                        top = ""
                    }
                    depth--
                } else if (depth == 1) {
                    top = top c
                }
            }
        }
        END { exit (found ? 0 : 1) }
    ' "$out_file"; then
        echo "FAIL [$name]: expected answer id=$ans_id status=$expected_status" >&2
        cat "$out_file" >&2
        exit 1
    fi
}

pass_case() {
    pass_count=$((pass_count + 1))
    echo "PASS [$pass_count]: $1"
}

# 0. Version check
run_expect version 0 "$cli" version
assert_contains version '"product":"archsig"'
assert_contains version '"version":"0.6.0"'
assert_contains version '"archsig/0.6.0"'
pass_case "version (0.6.0 / archsig/0.6.0)"

# 1. Existing family: operation & operation-edited
run_expect op_check 0 "$cli" check \
    --atom-definition "$assets/operation.atoms.json" \
    --law "$assets/operation.law" \
    --archmap "$assets/operation.archmap.json"
run_expect op_run 1 "$cli" run \
    --atom-definition "$assets/operation.atoms.json" \
    --law "$assets/operation.law" \
    --archmap "$assets/operation.archmap.json" \
    --ask 'v=evaluate(OperationReading.normalExit,bind.branch=@v/rejected)' \
    --ask 'c=check(OperationReading.guardedUpdate,bind.branch=@v/rejected)' \
    --ask 'h=check(OperationReading.rejectedReturnsNormally)' \
    --out "$work/out-operation"
assert_answer op_run v established
assert_answer op_run c established
assert_answer op_run h refuted
run_expect op_ed_check 0 "$cli" check \
    --atom-definition "$assets/operation-edited.atoms.json" \
    --law "$assets/operation-edited.law" \
    --archmap "$assets/operation-edited.archmap.json"
run_expect op_ed_run 1 "$cli" run \
    --atom-definition "$assets/operation-edited.atoms.json" \
    --law "$assets/operation-edited.law" \
    --archmap "$assets/operation-edited.archmap.json" \
    --ask 'v=evaluate(OperationReading.normalExit,bind.branch=@v/rejected)' \
    --ask 'c=check(OperationReading.guardedUpdate,bind.branch=@v/rejected)' \
    --ask 'h=check(OperationReading.rejectedReturnsNormally)' \
    --out "$work/out-operation-edited"
assert_answer op_ed_run v established
assert_answer op_ed_run c established
assert_answer op_ed_run h refuted
pass_case "existing-1: operation & operation-edited"

# 2. Existing family: connection
run_expect conn_check 0 "$cli" check \
    --atom-definition "$assets/connection.atoms.json" \
    --law "$assets/connection.law" \
    --archmap "$assets/connection.archmap.json"
run_expect conn_run 1 "$cli" run \
    --atom-definition "$assets/connection.atoms.json" \
    --law "$assets/connection.law" \
    --archmap "$assets/connection.archmap.json" \
    --ask 'd=check(Wiring.direct,bind.link=@v/connected)' \
    --ask 'q=check(Wiring.quantified,bind.link=@v/connected)' \
    --ask 'bad=check(Wiring.direct,bind.link=@v/bypassed)' \
    --ask 'badq=check(Wiring.quantified,bind.link=@v/bypassed)' \
    --ask 'found=check(Wiring.candidateExists,bind.link=@v/bypassed)' \
    --out "$work/out-connection"
assert_answer conn_run d established
assert_answer conn_run q established
assert_answer conn_run bad refuted
assert_answer conn_run badq refuted
assert_answer conn_run found established
pass_case "existing-2: connection"

# 3. Existing family: local
run_expect local_check 0 "$cli" check \
    --atom-definition "$assets/local.atoms.json" \
    --law "$assets/local.law" \
    --archmap "$assets/local.archmap.json"
run_expect local_loc 2 "$cli" run \
    --atom-definition "$assets/local.atoms.json" \
    --law "$assets/local.law" \
    --archmap "$assets/local.archmap.json" \
    --ask 's=build(Sum,on=@v/state)' \
    --ask 't=build(Tuple,on=@v/state)' \
    --ask 'sum=localize($s.object,using=Sum.move)' \
    --ask 'tuple=localize($t.object,using=Tuple.move)' \
    --ask 'fixedSum=localize($s.object)' \
    --ask 'fixedTuple=localize($t.object)' \
    --out "$work/out-local-loc"
assert_answer local_loc sum undetermined
assert_answer local_loc tuple established
assert_answer local_loc fixedSum undetermined
assert_answer local_loc fixedTuple established
assert_contains local_loc '"visibility_insufficient"'
assert_contains local_loc '"unsupported_algorithm"'
run_expect local_calc 1 "$cli" run \
    --atom-definition "$assets/local.atoms.json" \
    --law "$assets/local.law" \
    --archmap "$assets/local.archmap.json" \
    --ask 's=solve(Sum.balanced,using=Sum.move,on=@v/state)' \
    --ask 'r=repair(Sum.balanced,using=Sum.move,on=@v/state)' \
    --ask 'one=repair(Sum.pinned,using=Sum.move,on=@v/state)' \
    --ask 'q=quotient(Sum.totalValue,on=$s.domain,law=Sum.balanced,bind.s=@v/state)' \
    --ask 'bad=quotient(Sum.firstValue,on=$s.domain,law=Sum.balanced,bind.s=@v/state)' \
    --ask 'sol=quotient(Sum.firstValue,on=$s.solutions,law=Sum.balanced,bind.s=@v/state)' \
    --ask 'b=build(Tuple,on=@v/state)' \
    --ask 'l=localize($b.object,using=Tuple.move)' \
    --ask 'd=diagnose($l.system,degree=1,side=equation)' \
    --ask 'before=evaluate(Sum.totalValue,bind.s=@v/state)' \
    --ask 'after=evaluate(Sum.totalValue,on=$one.object,bind.s=@v/state)' \
    --ask 'equal=compare($before.value,to=$after.value,kind=value)' \
    --out "$work/out-local-calc"
assert_answer local_calc s established
assert_answer local_calc r refuted
assert_answer local_calc one established
assert_answer local_calc q established
assert_answer local_calc bad refuted
assert_answer local_calc sol established
assert_answer local_calc d established
assert_answer local_calc equal established
pass_case "existing-3: local (localize/solve/repair/quotient/diagnose/compare)"

# 4. Existing family: plan
run_expect plan_check 0 "$cli" check \
    --atom-definition "$assets/plan.atoms.json" \
    --law "$assets/plan.law" \
    --archmap "$assets/plan.archmap.json"
run_expect plan_run 1 "$cli" run \
    --atom-definition "$assets/plan.atoms.json" \
    --law "$assets/plan.law" \
    --archmap "$assets/plan.archmap.json" \
    --ask 'all=solve(Plans.enabled,using=Plans.configure,on=@v/target)' \
    --ask 'allRepair=repair(Plans.enabled,using=Plans.configure,on=@v/target)' \
    --ask 'one=solve(Plans.enabled,using=Plans.configure,on=@v/target,bind.p=@v/target)' \
    --ask 'oneRepair=repair(Plans.enabled,using=Plans.configure,on=@v/target,bind.p=@v/target)' \
    --out "$work/out-plan"
assert_answer plan_run all refuted
assert_answer plan_run allRepair refuted
assert_answer plan_run one established
assert_answer plan_run oneRepair established
pass_case "existing-4: plan (on vs bind)"

# 5. Existing family: transfer
run_expect transfer_check 0 "$cli" check \
    --atom-definition "$assets/transfer.atoms.json" \
    --law "$assets/transfer.law" \
    --archmap "$assets/transfer.archmap.json"
run_expect transfer_run 2 "$cli" run \
    --atom-definition "$assets/transfer.atoms.json" \
    --law "$assets/transfer.law" \
    --archmap "$assets/transfer.archmap.json" \
    --ask 'm=map(TransferModel.Transfer,on=@v/extract,reading=Representation,kind=object_algebra)' \
    --ask 'n=map(TransferModel.Transfer,on=@v/adapt,reading=Representation,kind=object_algebra)' \
    --ask 'd=map(TransferModel.Transfer,on=@v/direct,reading=Representation,kind=object_algebra)' \
    --ask 'c=compose($m.operation,then=$n.operation)' \
    --ask 'same=compare($c.operation,to=$d.operation,kind=action)' \
    --ask 'word=compare($c.operation,to=$d.operation,kind=word)' \
    --ask 'extractNames=check(TransferSafety.names,bind.t=@v/extract)' \
    --ask 'adaptNames=check(TransferSafety.names,bind.t=@v/adapt)' \
    --ask 'directNames=check(TransferSafety.names,bind.t=@v/direct)' \
    --out "$work/out-transfer"
assert_answer transfer_run m undetermined
assert_answer transfer_run n undetermined
assert_answer transfer_run d undetermined
assert_answer transfer_run c established
assert_answer transfer_run same established
assert_answer transfer_run word refuted
assert_answer transfer_run extractNames established
assert_answer transfer_run adaptNames established
assert_answer transfer_run directNames established
assert_contains transfer_run '"finite_primitive_domain"'
pass_case "existing-5: transfer (partial map + confirmed Operation)"

# 6. Existing family: callback
run_expect cb_check 0 "$cli" check \
    --atom-definition "$assets/callback.atoms.json" \
    --law "$assets/callback.law" \
    --archmap "$assets/callback.archmap.json"
run_expect cb_run 2 "$cli" run \
    --atom-definition "$assets/callback.atoms.json" \
    --law "$assets/callback.law" \
    --archmap "$assets/callback.archmap.json" \
    --ask 'staleEnter=check(Callbacks.skipEnter,bind.b=@v/hitStale)' \
    --ask 'staleVisit=check(Callbacks.visitHit,bind.b=@v/hitStale)' \
    --ask 'staleRead=check(Callbacks.readAfterVisit,bind.b=@v/hitStale)' \
    --ask 'freshEnter=check(Callbacks.skipEnter,bind.b=@v/hitFresh)' \
    --ask 'freshVisit=check(Callbacks.visitHit,bind.b=@v/hitFresh)' \
    --ask 'freshRead=check(Callbacks.readAfterVisit,bind.b=@v/hitFresh)' \
    --ask 'missRead=check(Callbacks.readAfterVisit,bind.b=@v/missFresh)' \
    --ask 'partialEnter=check(Callbacks.skipEnter,bind.b=@v/hitPartial)' \
    --out "$work/out-callback"
assert_answer cb_run staleEnter established
assert_answer cb_run staleVisit established
assert_answer cb_run staleRead refuted
assert_answer cb_run freshEnter established
assert_answer cb_run freshVisit established
assert_answer cb_run freshRead established
assert_answer cb_run missRead established
assert_answer cb_run partialEnter undetermined
assert_contains cb_run '"missing_observation"'
pass_case "existing-6: callback"

# 7. Existing family: path (law-fibers)
run_expect path_raw 1 "$cli" law-fibers --table "$assets/path-raw.json"
assert_contains path_raw '"adequate_on_table":false'
run_expect path_interp 0 "$cli" law-fibers --table "$assets/path-interpreted.json"
assert_contains path_interp '"adequate_on_table":true'
pass_case "existing-7: path (law-fibers)"

# 8. Existing family: rendering (law-fibers)
run_expect rend_dir 0 "$cli" law-fibers --table "$assets/rendering-directions.json"
assert_contains rend_dir '"adequate_on_table":true'
run_expect rend_act 1 "$cli" law-fibers --table "$assets/rendering-actions.json"
assert_contains rend_act '"adequate_on_table":false'
pass_case "existing-8: rendering (law-fibers)"

# 9. Existing family: common-loop (finite, integer, assembly)
run_expect cl_fin_miss 0 sh "$loop_script" "$cli" "$work/cl-finite-missing" finite missing
assert_answer cl_fin_miss d established
assert_answer cl_fin_miss a established
run_expect cl_fin_obs 1 sh "$loop_script" "$cli" "$work/cl-finite-observed" finite observed "$work/cl-finite-missing"
assert_answer cl_fin_obs small refuted
assert_answer cl_fin_obs wide established
assert_answer cl_fin_obs ap established
assert_answer cl_fin_obs ok established
run_expect cl_fin_reobs 0 sh "$loop_script" "$cli" "$work/cl-finite-reobserved" finite reobserved "$work/cl-finite-observed"
assert_answer cl_fin_reobs small established
run_expect cl_int_miss 0 sh "$loop_script" "$cli" "$work/cl-integer-missing" integer missing
assert_answer cl_int_miss d established
assert_answer cl_int_miss a established
run_expect cl_int_obs 1 sh "$loop_script" "$cli" "$work/cl-integer-observed" integer observed "$work/cl-integer-missing"
assert_answer cl_int_obs small refuted
assert_answer cl_int_obs wide established
assert_answer cl_int_obs ok established
run_expect cl_int_reobs 1 sh "$loop_script" "$cli" "$work/cl-integer-reobserved" integer reobserved "$work/cl-integer-observed"
assert_answer cl_int_reobs small refuted
assert_answer cl_int_reobs wide established
assert_answer cl_int_reobs ok established
run_expect cl_asm 0 sh "$loop_script" "$cli" "$work/cl-assembly" assembly observed
assert_answer cl_asm a established
assert_answer cl_asm ok established
assert_answer cl_asm owner established
assert_answer cl_asm m established
pass_case "existing-9: common-loop (finite/integer/assembly)"

# 10. New family: phase6-workflow
p6="$assets/phase6-workflow"
run_expect p6_digest 0 "$cli" digest --project "$p6/project.json"
assert_contains p6_digest '"format":"archsig.digest/1"'
assert_contains p6_digest '"namespace":"WorkflowModel"'
run_expect p6_check 0 "$cli" check --project "$p6/project.json"
assert_contains p6_check '"status":"complete"'
run_expect p6_inspect 0 "$cli" inspect --project "$p6/project.json"
assert_contains p6_inspect '"format":"archsig.inspect/1"'
assert_contains p6_inspect '"missing_slots"'
run_expect p6_proj_run 0 "$cli" run --project "$p6/project.json" --out "$work/out-p6-proj"
assert_answer p6_proj_run tot established
assert_answer p6_proj_run bal established
assert_answer p6_proj_run sh_pres established
assert_answer p6_proj_run sh_solve_ok established
run_expect p6_mixed 2 "$cli" run --project "$p6/project.json" --ask-file "$p6/queries.asks" --out "$work/out-p6-mixed"
assert_answer p6_mixed tot established
assert_answer p6_mixed bal established
assert_answer p6_mixed sh_pres established
assert_answer p6_mixed sh_solve_ok established
assert_answer p6_mixed sh_solve_miss undetermined
assert_answer p6_mixed need_sh established
assert_contains p6_mixed '"unobserved_dependency"'
assert_contains p6_mixed '"field":"WorkflowModel.Ledger.pending"'
run_expect p6_insp_res 0 "$cli" inspect --result "$work/out-p6-proj" --answer sh_solve_ok
assert_contains p6_insp_res '"format":"archsig.inspect-result/1"'
run_expect p6_ev 0 "$cli" evidence --project "$p6/project.json" --root "$p6" --all
assert_contains p6_ev '"format":"archsig.evidence.report/1"'
assert_contains p6_ev '"all_fresh":true'
run_expect p6_ev_v2 0 "$cli" evidence --archmap "$p6/workflow-v2.archmap.json" --root "$p6" --all
assert_contains p6_ev_v2 '"format":"archsig.evidence.report/1"'
assert_contains p6_ev_v2 '"all_fresh":true'
run_expect p6_imp 0 "$cli" impact --project "$p6/project.json" --root "$p6" --ask-file "$p6/queries.asks"
assert_contains p6_imp '"format":"archsig.impact/1"'
assert_contains p6_imp '"has_impact":false'
mkdir -p "$work/stale-root"
cp "$p6/sample_source.txt" "$work/stale-root/sample_source.txt"
printf '\n# modified in isolated copy\n' >> "$work/stale-root/sample_source.txt"
run_expect p6_imp_stale 0 "$cli" impact --project "$p6/project.json" --root "$work/stale-root" --ask-file "$p6/queries.asks"
assert_contains p6_imp_stale '"format":"archsig.impact/1"'
assert_contains p6_imp_stale '"has_impact":true'
assert_contains p6_imp_stale '"invalidation_cone":['
run_expect p6_reobs_obs 0 "$cli" reobserve \
    --before-archmap "$p6/workflow.archmap.json" \
    --before-ask 'z=check(Workflow.zeroPending,bind.s=@v1/acc1)' \
    --atom-definition "$p6/workflow.atoms.json" \
    --law "$p6/workflow.law" \
    --archmap "$p6/workflow-v2.archmap.json" \
    --ask 'z=check(Workflow.zeroPending,bind.s=@v1/acc1)' \
    --out "$work/out-p6-reobs-obs"
assert_contains p6_reobs_obs '"format":"archsig.reobservation.summary/1"'
assert_contains p6_reobs_obs '"exit_code":0,"format":"archsig.summary/1","status":"complete"'
assert_contains p6_reobs_obs '"exit_code":2,"format":"archsig.summary/1","status":"partial"'
assert_contains p6_reobs_obs '"id":"z","outputs":{},"question":"check","status":"established"'
assert_contains p6_reobs_obs '"status":"undetermined"}],"exit_code":2'
run_expect p6_reobs_sh 0 "$cli" reobserve \
    --before-archmap "$p6/workflow.archmap.json" \
    --before-ask 's=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
    --atom-definition "$p6/workflow.atoms.json" \
    --law "$p6/workflow.law" \
    --archmap "$p6/workflow-v2.archmap.json" \
    --ask 's=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
    --out "$work/out-p6-reobs-sh"
assert_contains p6_reobs_sh '"format":"archsig.reobservation.summary/1"'
assert_contains p6_reobs_sh '"current_status":"established"'
assert_contains p6_reobs_sh '"previous_status":"established"'
assert_contains p6_reobs_sh '"snf_reuse":'
pass_case "new-1: phase6-workflow (digest/check/inspect/project/mixed/needed/evidence/impact/reobserve)"

# 11. New family: shigure-design-paths
dp="$assets/shigure-design-paths"
run_expect dp_check 0 "$cli" check \
    --atom-definition "$dp/design-paths.atoms.json" \
    --law "$dp/design-paths.law" \
    --archmap "$dp/design-paths.archmap.json"
run_expect dp_run 1 "$cli" run \
    --atom-definition "$dp/design-paths.atoms.json" \
    --law "$dp/design-paths.law" \
    --archmap "$dp/design-paths.archmap.json" \
    --ask 'pres=shigure_preservation(DesignPaths.SplitSolved)' \
    --ask 'solv=shigure_solve(DesignPaths.SplitSolved)' \
    --ask 'ref=shigure_solve(DesignPaths.SplitRefuted)' \
    --ask 'inter=shigure_interaction(DesignPaths.SplitUniversal)' \
    --ask 'diag=shigure_diagram(DesignPaths.ForkSquare)' \
    --ask 'path=shigure_path(DesignPaths.SimpleStepPath)' \
    --ask 'tr=shigure_transfer(DesignPaths.SimpleTransfer)' \
    --out "$work/out-design-paths"
assert_answer dp_run pres established
assert_answer dp_run solv established
assert_answer dp_run ref refuted
assert_answer dp_run inter established
assert_answer dp_run diag established
assert_answer dp_run path established
assert_answer dp_run tr established
assert_contains dp_run '"domain_relation":"full_isomorphic"'
pass_case "new-2: shigure-design-paths (preservation/solve/interaction/diagram/path/transfer)"

# 12. New family: shigure-families-diag
fd="$assets/shigure-families-diag"
run_expect fd_check 0 "$cli" check \
    --atom-definition "$fd/families-diag.atoms.json" \
    --law "$fd/families-diag.law" \
    --archmap "$fd/families-diag.archmap.json"
run_expect fd_run 2 "$cli" run \
    --atom-definition "$fd/families-diag.atoms.json" \
    --law "$fd/families-diag.law" \
    --archmap "$fd/families-diag.archmap.json" \
    --ask 'rob=shigure_robustness(FamiliesDiag.ExistentialRob)' \
    --ask 'chev=shigure_chevalley(FamiliesDiag.HypChev)' \
    --ask 'obs=shigure_observations(FamiliesDiag.MinimalObs)' \
    --ask 'lift_ok=shigure_lift(FamiliesDiag.LinearLift,snapshot=snap1)' \
    --ask 'lift_unobs=shigure_lift(FamiliesDiag.LinearLift,snapshot=snap_missing)' \
    --ask 'art=shigure_artin(FamiliesDiag.QuadArtin,snapshot=snap1)' \
    --ask 'diag=shigure_diagnostics(FamiliesDiag.CycleDiag)' \
    --ask 'atl=shigure_atlas(FamiliesDiag.TriangleAtlas,snapshot=snap1)' \
    --out "$work/out-families-diag"
assert_answer fd_run rob established
assert_answer fd_run chev refuted
assert_answer fd_run obs established
assert_answer fd_run lift_ok established
assert_answer fd_run lift_unobs undetermined
assert_answer fd_run art refuted
assert_answer fd_run diag established
assert_answer fd_run atl established
assert_contains fd_run '"unobserved_dependency"'
assert_contains fd_run '"detection_order_nu":2'
pass_case "new-3: shigure-families-diag (robustness/chevalley/observations/lift/artin/diagnostics/atlas)"

# 13. New family: shigure-observation-core
oc="$assets/shigure-observation-core"
run_expect oc_check 0 "$cli" check \
    --atom-definition "$oc/obs-core.atoms.json" \
    --law "$oc/obs-core.law" \
    --archmap "$oc/obs-core.archmap.json"
run_expect oc_run 1 "$cli" run \
    --atom-definition "$oc/obs-core.atoms.json" \
    --law "$oc/obs-core.law" \
    --archmap "$oc/obs-core.archmap.json" \
    --root "$oc" \
    --ask 'occ=shigure_occurrence(ObsCore.ContextQuot)' \
    --ask 'mus=shigure_partial(ObsCore.InconsistentMus)' \
    --ask 'corr=shigure_partial(ObsCore.CorrelatedEval)' \
    --ask 'rev=shigure_revision(ObsCore.ConeSpan)' \
    --ask 'conf=shigure_multisource(ObsCore.ThreeWayConflict)' \
    --ask 'supp=shigure_multisource(ObsCore.MinimalSupports)' \
    --ask 'tri=shigure_multisource(ObsCore,snapshot=v1,bind.Service=@v1/svc1)' \
    --out "$work/out-obs-core"
assert_answer oc_run occ established
assert_answer oc_run mus refuted
assert_answer oc_run corr established
assert_answer oc_run rev established
assert_answer oc_run conf refuted
assert_answer oc_run supp established
assert_answer oc_run tri refuted
assert_contains oc_run '"minimal_inconsistent_subsets":[["r1","r2"]]'
assert_contains oc_run '"supervaluation":"true"'
assert_contains oc_run '"invalidation_cone":["eta","xi"]'
assert_contains oc_run '"minimal_conflict_sets":[["s_ab","s_ac","s_bc"]]'
assert_contains oc_run '"priority":"high_llm_candidate"'
assert_contains oc_run '"line_start":2'
assert_contains oc_run '"line_start":4'
run_expect oc_ev 0 "$cli" evidence --archmap "$oc/obs-core.archmap.json" --root "$oc" --all
assert_contains oc_ev '"format":"archsig.evidence.report/1"'
assert_contains oc_ev '"all_fresh":true'
pass_case "new-4: shigure-observation-core (occurrence/partial/revision/multisource + candidates + --root)"

# 14. New family: static-analysis-intake
sa="$assets/static-analysis-intake"
run_expect sa_check 0 "$cli" check \
    --atom-definition "$sa/intake.atoms.json" \
    --law "$sa/intake.law" \
    --archmap "$sa/intake.archmap.json"
run_expect sa_ev 0 "$cli" evidence --archmap "$sa/intake.archmap.json" --root "$sa" --all
assert_contains sa_ev '"format":"archsig.evidence.report/1"'
assert_contains sa_ev '"all_fresh":true'
run_expect sa_run 1 "$cli" run \
    --atom-definition "$sa/intake.atoms.json" \
    --law "$sa/intake.law" \
    --archmap "$sa/intake.archmap.json" \
    --root "$sa" \
    --ask 'eff=check(RetryPolicyRule.matchesEffective,bind.p=@v1_static/policy1)' \
    --ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v1_static,bind.RetryPolicy=@v1_static/policy1)' \
    --out "$work/out-static-analysis-intake"
assert_answer sa_run eff established
assert_answer sa_run tri refuted
assert_contains sa_run '"minimal_conflict_sets":[["o_llm_spec"]]'
assert_contains sa_run '"support":["c_spec_static"]'
assert_contains sa_run '"priority":"high_llm_candidate"'
assert_contains sa_run '"origin_kinds":["llm_candidate"]'
assert_contains sa_run '"origin_kinds":["static_analysis"]'
assert_contains sa_run '"line_start":3'
assert_contains sa_run '"line_start":2'
run_expect sa_reobs 0 "$cli" reobserve \
    --before-archmap "$sa/intake.archmap.json" \
    --before-ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v1_static,bind.RetryPolicy=@v1_static/policy1)' \
    --atom-definition "$sa/intake.atoms.json" \
    --law "$sa/intake.law" \
    --archmap "$sa/intake-resolved.archmap.json" \
    --ask 'tri=shigure_multisource(RetryPolicyRule,snapshot=v2_resolved,bind.RetryPolicy=@v2_resolved/policy1)' \
    --out "$work/out-static-analysis-reobs"
assert_contains sa_reobs '"format":"archsig.reobservation.summary/1"'
assert_contains sa_reobs '"previous_status":"refuted"'
assert_contains sa_reobs '"current_status":"established"'
assert_contains sa_reobs '"all_sources_consistent":true'
run_expect sa_bad 65 "$cli" check \
    --atom-definition "$sa/intake.atoms.json" \
    --law "$sa/intake-conclusion-rejected.law"
if ! grep -F -- 'conclusion injection is forbidden' "$work/sa_bad.stderr.txt" >/dev/null 2>&1; then
    echo "FAIL [sa_bad]: stderr missing expected conclusion-injection rejection message" >&2
    cat "$work/sa_bad.stderr.txt" >&2
    exit 1
fi
pass_case "new-5: static-analysis-intake (static_analysis + candidates triage + reobserve + conclusion-injection rejection)"

# 15. New family: tla-bridge (ArchSig -> TLA+ export, TLC log ingest, counterexample recheck, candidate narrowing, fail-closed checks; zero Java/TLC runtime dependency)
tb="$assets/tla-bridge"
tb_work="$work/tla-bridge-run"
mkdir -p "$tb_work"
cp "$tb/sample_claim_protocol.txt" "$tb_work/sample_claim_protocol.txt"
run_expect tb_check 0 "$cli" check \
    --atom-definition "$tb/claim.atoms.json" \
    --law "$tb/claim.law" \
    --archmap "$tb/claim.archmap.json"
run_expect tb_exp_a 0 "$cli" tla export \
    --atom-definition "$tb/claim.atoms.json" \
    --law "$tb/claim.law" \
    --archmap "$tb/claim.archmap.json" \
    --reading ClaimNonAtomic --snapshot cand_a --subject state_a --module ClaimNonAtomic \
    --bound w1_phase=0..2 --bound w2_phase=0..2 --bound claimed=0..2 --bound capacity=1..1 \
    --check-deadlock true --out "$tb_work/cand-a" --create-parents --overwrite
assert_contains tb_exp_a '"format":"archsig.tla-export/1"'
assert_contains tb_exp_a '"correspondence_kind":"finite_model_bounded"'
run_expect tb_exp_b 0 "$cli" tla export \
    --atom-definition "$tb/claim.atoms.json" \
    --law "$tb/claim.law" \
    --archmap "$tb/claim.archmap.json" \
    --reading ClaimAtomic --snapshot cand_b --subject state_b --module ClaimAtomic \
    --bound w1_phase=0..2 --bound w2_phase=0..2 --bound claimed=0..2 --bound capacity=1..1 \
    --check-deadlock true --out "$tb_work/cand-b" --create-parents --overwrite
assert_contains tb_exp_b '"format":"archsig.tla-export/1"'
assert_contains tb_exp_b '"correspondence_kind":"finite_model_bounded"'
cp "$tb/tlc-cand-a.log" "$tb_work/cand-a/tlc.log"
cp "$tb/tlc-cand-b.log" "$tb_work/cand-b/tlc.log"
run_expect tb_ing_a 0 "$cli" tla ingest \
    --mapping "$tb_work/cand-a/tla-mapping.json" \
    --tlc-log "$tb_work/cand-a/tlc.log" \
    --archmap "$tb/claim.archmap.json" \
    --root "$tb_work" \
    --snapshot-id tla_cand_a \
    --record-entity ClaimModel.TlaCheckRecord \
    --record-subject rec_cand_a \
    --out "$tb_work/after-a.archmap.json" --overwrite
assert_contains tb_ing_a '"verdict":"counterexample_found"'
assert_contains tb_ing_a '"correspondence_kind":"counterexample_refutation"'
assert_contains tb_ing_a '"ingested_origin_mode":"proposed"'
assert_contains tb_ing_a '"violated_law":"ClaimNonAtomic.withinCapacity"'
run_expect tb_ing_b 0 "$cli" tla ingest \
    --mapping "$tb_work/cand-b/tla-mapping.json" \
    --tlc-log "$tb_work/cand-b/tlc.log" \
    --archmap "$tb_work/after-a.archmap.json" \
    --root "$tb_work" \
    --snapshot-id tla_cand_b \
    --record-entity ClaimModel.TlaCheckRecord \
    --record-subject rec_cand_b \
    --out "$tb_work/after-both.archmap.json" --overwrite
assert_contains tb_ing_b '"verdict":"bounded_pass"'
assert_contains tb_ing_b '"correspondence_kind":"finite_model_bounded"'
assert_contains tb_ing_b '"ingested_origin_mode":"proposed"'
assert_contains tb_ing_b '"bounded_variable_count":4'
run_expect tb_ev 0 "$cli" evidence --archmap "$tb_work/after-both.archmap.json" --root "$tb_work" --all
assert_contains tb_ev '"format":"archsig.evidence.report/1"'
assert_contains tb_ev '"all_fresh":true'
run_expect tb_run 1 "$cli" run \
    --atom-definition "$tb/claim.atoms.json" \
    --law "$tb/claim.law" \
    --archmap "$tb_work/after-both.archmap.json" \
    --ask 'init_a=check(ClaimNonAtomic.withinCapacity,bind.s=@cand_a/state_a)' \
    --ask 'ce_a=check(ClaimNonAtomic.withinCapacity,bind.s=@tla_cand_a/state_a_ce)' \
    --ask 'sel_a=check(ClaimSelection.candidateSurvivesBoundedCheck,bind.r=@tla_cand_a/rec_cand_a)' \
    --ask 'sel_b=check(ClaimSelection.candidateSurvivesBoundedCheck,bind.r=@tla_cand_b/rec_cand_b)' \
    --ask 'unbounded_b=check(ClaimSelection.unboundedDomainExhausted,bind.r=@tla_cand_b/rec_cand_b)' \
    --out "$work/out-tla-bridge"
assert_answer tb_run init_a established
assert_answer tb_run ce_a refuted
assert_answer tb_run sel_a refuted
assert_answer tb_run sel_b established
assert_answer tb_run unbounded_b refuted
run_expect tb_unsup 69 "$cli" tla export \
    --atom-definition "$tb/claim.atoms.json" \
    --law "$tb/claim.law" \
    --archmap "$tb/claim.archmap.json" \
    --reading ClaimUnsupported --snapshot cand_a --subject state_a \
    --bound w1_phase=0..2 --bound w2_phase=0..2 --bound claimed=0..2 --bound capacity=1..1 \
    --out "$tb_work/bad-unsup"
run_expect tb_nobound 65 "$cli" tla export \
    --atom-definition "$tb/claim.atoms.json" \
    --law "$tb/claim.law" \
    --archmap "$tb/claim.archmap.json" \
    --reading ClaimAtomic --snapshot cand_b --subject state_b \
    --out "$tb_work/bad-nobound"
run_expect tb_swap 65 "$cli" tla ingest \
    --mapping "$tb_work/cand-a/tla-mapping.json" \
    --tlc-log "$tb_work/cand-b/tlc.log" \
    --archmap "$tb/claim.archmap.json" \
    --root "$tb_work" \
    --out "$tb_work/bad-swap.archmap.json"
printf 'TLC2 Version 2.18\nStarting...\n' > "$tb_work/truncated.log"
run_expect tb_trunc 65 "$cli" tla ingest \
    --mapping "$tb_work/cand-b/tla-mapping.json" \
    --tlc-log "$tb_work/truncated.log" \
    --archmap "$tb/claim.archmap.json" \
    --root "$tb_work" \
    --out "$tb_work/bad-trunc.archmap.json"
pass_case "new-6: tla-bridge (tla export/ingest + counterexample recheck + candidate narrowing + fail-closed checks)"

echo "ALL $pass_count CHECKS PASSED."
