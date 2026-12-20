import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Numbering

/-!
# 20.6 節　有限型での核の像の包含判定

## Implementation notes

行と列の順序は答えに影響しないと `matrix_lifts_iff` で分かる。
そこで構成20.8 と同じく番号は判定中だけ使用し、`Trunc` から順序を取り出さない。
-/

namespace SHIGURE.LawSupport.FaceTest

variable {k X Y Z W : Type*} [Field k] [DecidableEq k]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

/-- 20.6 節の有限型上の包含判定。入力は三つの写像とその定義域・値域の有限表。 -/
def decideLifts (A : (X → k) →ₗ[k] (Y → k)) (B : (X → k) →ₗ[k] (Z → k))
    (C : (W → k) →ₗ[k] (Z → k)) : Decidable (Lifts A B C) :=
  Trunc.recOnSubsingleton (Fintype.truncEquivFin X) fun a =>
  Trunc.recOnSubsingleton (Fintype.truncEquivFin Y) fun b =>
  Trunc.recOnSubsingleton (Fintype.truncEquivFin Z) fun c =>
  Trunc.recOnSubsingleton (Fintype.truncEquivFin W) fun d =>
    letI := decideMatrix (matrix a.symm b.symm A) (matrix a.symm c.symm B)
      (matrix d.symm c.symm C)
    decidable_of_iff _ (matrix_lifts_iff a.symm b.symm c.symm d.symm A B C)

end SHIGURE.LawSupport.FaceTest
