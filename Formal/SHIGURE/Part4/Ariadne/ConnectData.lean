import Formal.SHIGURE.Part4.Ariadne.MayerExact
import Formal.SHIGURE.Part4.Ariadne.GapCriterion

/-! # The connecting morphism on the overlap in Theorem 11.6

## Implementation notes

Use the actual long exact sequence of (11.6) in mathlib. In the
chosen biproduct the lift of the difference is a pair of negative
corrections. The sign on each component matters since the two
restrictions are subtracted in the order left minus right.
-/

noncomputable section
namespace SHIGURE.Ariadne.Connect
open CategoryTheory Quiver Limits LocalKernel Mayer Gap
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- The connecting map from relative overlap cohomology to global cohomology. -/
def connecting (P U W : Closed K) (H : Frame K R) (c : Closed.Covers (pieces U W)) :
    (complex P (U.inter W) H).homology 1 ⟶ (P.relative H).homology 2 :=
  (short_exact P U W H c).δ 1 2 rfl

/-- The two negative corrections in the middle complex. -/
def negativePair (A : LocalRepair H P U) (B : LocalRepair H P W) :
    (complex P U H ⊞ complex P W H).X 1 :=
  (coordinates _ _ 1).symm (ULift.up (-A.solve.h), ULift.up (-B.solve.h))

/-- Read both signs of the chosen lift in the biproduct coordinates of (11.6). -/
theorem negativePair_coordinates (A : LocalRepair H P U) (B : LocalRepair H P W) :
    coordinates (complex P U H) (complex P W H) 1 (negativePair A B) =
      (ULift.up (-A.solve.h), ULift.up (-B.solve.h)) :=
  (coordinates _ _ 1).apply_symm_apply _

/-- Closure of the global defect in the native relative complex. -/
theorem closed (P : Closed K) (H : Frame K R) (e : P.Fixed H) (a : H.Coherent) :
    (P.relative H).d 2 3 (ULift.up (P.defect H e)) = 0 := by
  rw [P.relative_d H 2]
  exact congrArg ULift.up (P.defect_closed H e a)

/-- The class of the positive defect, in the target of the connecting map. -/
def defectClass (P : Closed K) (H : Frame K R) (e : P.Fixed H) (a : H.Coherent) :
    (P.relative H).homology 2 :=
  cls _ 2 (ULift.up (P.defect H e)) (closed P H e a)

end SHIGURE.Ariadne.Connect
