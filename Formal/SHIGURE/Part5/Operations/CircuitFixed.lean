import Formal.SHIGURE.Part5.Operations.ReadTest

/-!
# §16.5 末尾　単辺の両端を固定したときの反例

## Implementation notes

定義16.1 のループでは始点と終点を別々に動かせないため、二頂点を Bool で区別する。
構成16.12 の複体では終点だけを動かすと任意の辺値が補正の微分になる。
両端の固定は商群での補正値が零という条件で課す。原始操作の表示に零を要求すると、
商で同じ作用をする別の表示も除いてしまうためである。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation.Circuit

/-- §16.5 末尾の無番号例。定義16.1 のセル系で false から true へ一辺だけ置く。 -/
private def segment : Cells where
  V := Bool
  E := Unit
  F := Empty
  s _ := false
  t _ := true
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 f := f.elim
  v1 f := f.elim
  v2 f := f.elim

/-- §16.5 の単辺は端点が異なり面も重複辺もないので構成16.12 の仮定を満たす。 -/
private theorem segment_simple : Simple segment where
  noFace := inferInstanceAs (IsEmpty Empty)
  distinct _ := Bool.false_ne_true
  unique := fun _ _ _ => rfl

/-- §16.5 の単辺では構成16.12 の任意の辺値を終点だけの補正で実現できる。 -/
private theorem segment_diff_surjective : Function.Surjective (diff segment noneRelated) := by
  intro g
  refine ⟨fun v : Bool => if v then g () else 0, ?_⟩
  funext e
  rw [diff_apply]
  exact sub_zero (g e)

/-- §16.5 末尾の通常の一次コホモロジーの計算。構成16.12 の全ての類を
辺値で代表し、`segment_diff_surjective` で各代表の原像を得る。 -/
private theorem segment_h1_zero (c : (actual segment noneRelated).homology 1) : c = 0 := by
  obtain ⟨g, rfl⟩ := toEdgeClass_surjective segment noneRelated c
  rw [toEdgeClass_apply, edgeClass_zero_iff]
  exact segment_diff_surjective g

/-- §16.5 末尾の非零不一致を作る遷移。例16.14 と同じ原始操作を一回使う。 -/
private def unitShift (_ : segment.E) : Moves noneRelated := step noneRelated ((), ())

/-- §16.5 の単辺の両端を零に取る。例16.14 の読取値 1 が不一致の非零性を保証する。 -/
private theorem segment_mismatch_ne_zero : mismatch segment noneRelated unitShift 0 () ≠ 0 := by
  rw [mismatch_apply segment noneRelated unitShift 0 segment_simple,
    transition_forward segment noneRelated unitShift segment_simple,
    Pi.zero_apply, Pi.zero_apply, zero_add, sub_zero]
  intro h
  have hread := congrArg (fun x => readout Triangle.data noneRelated preserves x
    (label Triangle.data ((), ()))) h
  simp only [unitShift, readout_step, map_zero, Pi.zero_apply] at hread
  exact one_ne_zero hread

/-- §16.5 末尾の無番号例。二頂点一辺の単純グラフで、例16.14 と同じ一操作を
単位遷移にとる。通常の一次コホモロジーは零で、終点で一回作用すれば整合する。
一方、両端を零に固定すると非零不一致を消せない。全てのデータと仮定をここで与える。 -/
theorem fixed_endpoints_counterexample :
    ∃ K : Cells.{0}, Simple K ∧ ∃ e : K.E, (∀ f : K.E, f = e) ∧
      (∀ v : K.V, v = K.s e ∨ v = K.t e) ∧ Function.Surjective (diff K noneRelated) ∧
      (∀ c : (actual K noneRelated).homology 1, c = 0) ∧
      ∃ ξ : K.E → Moves noneRelated, ξ e = step noneRelated ((), ()) ∧
        mismatch K noneRelated ξ 0 e ≠ 0 ∧
        transition K noneRelated ξ (K.s e) (K.t e) (act noneRelated 0 0) =
          act noneRelated 0 (Finsupp.single ((), ()) 1) ∧
        ¬ ∃ n : K.V → Moves noneRelated, n (K.s e) = 0 ∧ n (K.t e) = 0 ∧
          diff K noneRelated n = mismatch K noneRelated ξ 0 := by
  refine ⟨segment, segment_simple, (), fun _ => rfl, ?_, segment_diff_surjective,
    segment_h1_zero, unitShift, rfl, segment_mismatch_ne_zero, ?_, ?_⟩
  · intro v
    cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [act_zero, act_single]
    exact transition_forward segment noneRelated unitShift segment_simple () 0
  · rintro ⟨n, hs, ht, hn⟩
    have h := (diff_eq_mismatch_iff segment noneRelated unitShift 0 segment_simple n).mp hn ()
    rw [zero_add, hs, ht] at h
    apply segment_mismatch_ne_zero
    rw [mismatch_apply segment noneRelated unitShift 0 segment_simple, sub_eq_zero]
    exact h

end SHIGURE.Diagnostic.Operation.Circuit
