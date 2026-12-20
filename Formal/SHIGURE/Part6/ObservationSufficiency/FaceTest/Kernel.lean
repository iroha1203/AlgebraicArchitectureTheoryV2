import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Generators

/-!
# 20.6 節　有限行列に対する核の像の包含判定

## Implementation notes

面を含む比較では、閉じる条件と完全元になる条件を同時に扱う。
二つの検査を `B (ker A) ⊆ im C` の形に揃え、補題19.6 の消去で得た核の
各生成列にだけ右辺の可解性検査を適用する。体の全元を列挙する必要はない。
-/

namespace SHIGURE.LawSupport.FaceTest

open Smith Matrix

/-- 20.6 節の二つの検査に共通の条件。線形写像のときは `B (ker A) ⊆ im C`。 -/
def Lifts {X Y Z W : Type*} [Zero Y] (A : X → Y) (B : X → Z) (C : W → Z) : Prop :=
  ∀ x, A x = 0 → ∃ w, C w = B x

variable {k : Type*} [Field k] [DecidableEq k] {m n p q : ℕ}
  (A : Mat k m n) (B : Mat k p n) (C : Mat k p q)

/-- 補題19.6 の消去から得た核の各列を `B` で送り、`C` に沿って持ち上げればよい。
逆向きでは自由変数を零にして求めた解を列に並べ、任意の解の持ち上げを作る。 -/
theorem lifts_iff_columns :
    Lifts A.mulVec B.mulVec C.mulVec ↔
      ∀ i, ∃ w, C *ᵥ w = B *ᵥ (fieldForm A).kernelMatrix.col i := by
  constructor
  · intro h i
    exact h _ (((fieldForm A).kernelMatrix_iff _).mpr
      ⟨Pi.single i 1, Matrix.mulVec_single_one _ _⟩)
  · intro h x hx
    let K := (fieldForm A).kernelMatrix
    let W := Matrix.of fun j i => (fieldForm C).solution (B *ᵥ K.col i) 0 j
    have hw : C * W = B * K := by
      ext j i
      exact congrFun ((fieldForm C).solution_spec _ (((fieldForm C).exists_iff _).mp (h i)) 0) j
    obtain ⟨t, rfl⟩ := ((fieldForm A).kernelMatrix_iff x).mp hx
    refine ⟨W *ᵥ t, ?_⟩
    rw [Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec]

/-- 20.6 節の包含判定。空の核基底、行または列が零本の場合も扱う。 -/
def decideMatrix : Decidable (Lifts A.mulVec B.mulVec C.mulVec) :=
  letI : ∀ i, Decidable (∃ w, C *ᵥ w = B *ᵥ (fieldForm A).kernelMatrix.col i) :=
    fun _ => (fieldForm C).decideImage _
  decidable_of_iff _ (lifts_iff_columns A B C).symm

end SHIGURE.LawSupport.FaceTest
