import Formal.SHIGURE.Part4.Ariadne.IntegrateData

/-! # Choice independence of the obstruction in (11.7)

## Implementation notes

Pass to the kernel by the isomorphism of Theorem 11.6. This compares
the images of both representatives with a single defect class without
choosing representatives for either of the two restriction images.
-/

noncomputable section
namespace SHIGURE.Ariadne.Integrate
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect Omega
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Two choices of both local repairs give exactly the same element of the quotient. -/
theorem independent (A A' : LocalRepair H P U) (B B' : LocalRepair H P W)
    (c : Closed.Covers (pieces U W)) : obstruction A B = obstruction A' B' := by
  obtain ⟨e, a⟩ := conditions A B c
  apply (Omega.equivalence P U W H c).injective
  apply Subtype.ext
  rw [obstruction_value A B c e a, obstruction_value A' B' c e a]

/-- The kernel description compares vanishing with the positive defect. -/
theorem zero_iff (A : LocalRepair H P U) (B : LocalRepair H P W)
    (c : Closed.Covers (pieces U W)) (e : P.Fixed H) (a : H.Coherent) :
    obstruction A B = 0 ↔ defectClass P H e a = 0 := by
  rw [← obstruction_value A B c e a]
  exact ((Omega.equivalence P U W H c).map_eq_zero_iff).symm.trans
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end SHIGURE.Ariadne.Integrate
