import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Examples

/-!
# 20.6 節の検査例　検査の返す値と反例集合

## Implementation notes

同一の有限表で面の有無だけを変えて、全支持安全性の判定と反例集合の両方を
確認する。逆向きの対応では、単射性検査の失敗する核の元も明示する。
-/

namespace SHIGURE.LawSupport.FaceTest.Example

open Diagnostic

variable (k : Type*) [Field k]

/-- 一点から面なしのループへ、唯一の頂点を送る対応。 -/
def inclusion : CellMap point (loop Empty) :=
  ⟨fun _ => (), Empty.elim, Empty.elim⟩

/-- 元に辺も面もないので対応条件を満たす。 -/
theorem inclusion_compatible : inclusion.Compatible :=
  ⟨fun e => Empty.elim e, fun e => Empty.elim e, fun f => Empty.elim f,
    fun f => Empty.elim f⟩

/-- 一点からの対応では定数 1 のループを検出できず、単射性の条件が破れる。 -/
theorem inclusion_fails : ¬ Reflects k inclusion := by
  intro h
  have hz : system k inclusion (fun _ => 1) = 0 := by
    funext i
    cases i with
    | inl e => exact Empty.elim e
    | inr f => exact Empty.elim f
  obtain ⟨a, ha⟩ := h _ hz
  have he := congrFun ha ()
  change a () - a () = 1 at he
  exact zero_ne_one ((sub_self _).symm.trans he)

open Matrix Smith

/-- 核が全体のときも、最後の行列が恒等ならば全ての右辺を持ち上げられる。 -/
theorem lifts_identity :
    Lifts (0 : Mat k 1 1).mulVec (1 : Mat k 1 1).mulVec (1 : Mat k 1 1).mulVec :=
  fun x _ => ⟨x, rfl⟩

/-- 同じ入力で最後の行列だけを零にすると、右辺 1 を持ち上げられない。 -/
theorem not_lifts_zero :
    ¬ Lifts (0 : Mat k 1 1).mulVec (1 : Mat k 1 1).mulVec (0 : Mat k 1 1).mulVec := by
  intro h
  obtain ⟨w, hw⟩ := h 1 (Matrix.zero_mulVec _)
  rw [Matrix.zero_mulVec, Matrix.one_mulVec] at hw
  exact zero_ne_one (congrFun hw 0)

variable [DecidableEq k]

/-- 連立系の検査に用いる包含判定が、上の両表を区別する。 -/
theorem decideMatrix_pair :
    @decide _ (decideMatrix (p := 1) (q := 1) (0 : Mat k 1 1) 1 1) = true ∧
    @decide _ (decideMatrix (p := 1) (q := 1) (0 : Mat k 1 1) 1 0) = false :=
  ⟨@decide_eq_true _ (decideMatrix (p := 1) (q := 1) (0 : Mat k 1 1) 1 1)
      (lifts_identity k),
    @decide_eq_false _ (decideMatrix (p := 1) (q := 1) (0 : Mat k 1 1) 1 0)
      (not_lifts_zero k)⟩

/-- 面があるとき、20.6 節の全支持検査は安全と答える。 -/
theorem accept_filled :
    @decide _ (testSafe k (data Unit) (loopTable Unit) pointTable) = true :=
  @decide_eq_true _ (testSafe k (data Unit) (loopTable Unit) pointTable) (filled_safe k)

/-- 面がないとき、20.6 節の全支持検査は不安全と答える。 -/
theorem reject_bare :
    @decide _ (testSafe k (data Empty) (loopTable Empty) pointTable) = false :=
  @decide_eq_false _ (testSafe k (data Empty) (loopTable Empty) pointTable)
    (fun h => bare_fails k (h Set.univ))

/-- 面があるとき、どの支持も失敗集合に現れない。 -/
theorem filled_failures :
    failures k (data Unit) (loopTable Unit) pointTable = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp fun h =>
    (failures_nonempty k _ _ _).mp h (filled_safe k)

/-- 面を取り去ると、検査が返す反例の中に全支持がある。 -/
theorem bare_failures :
    Finset.univ ∈ failures k (data Empty) (loopTable Empty) pointTable := by
  rw [mem_failures, Finset.coe_univ]
  exact bare_fails k

end SHIGURE.LawSupport.FaceTest.Example
