import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverEquivalence

/-! # Vanishing and the signed total equation in (12.3) -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)

open LocalKernel
variable [Finite I] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  (P : Closed K) {R : Selection p q X} (H : Frame K R)
variable [LinearOrder I] (h : Closed.Covers U)
open HomologicalComplex Recovery
variable (e : P.Fixed H) (a : H.Coherent)

/-- Negating the primitive accounts for the sign of the repair equation. -/
theorem solvable :
    marked U P H e a = 0 ↔
      Nonempty (Recovery.Object (atlas U P H).grid.total
        ((atlas U P H).compare.f 2 (residual P H e))) := by
  refine (Gap.cls_zero_iff (atlas U P H).grid.total 1
    ((atlas U P H).compare.f 2 (residual P H e))
    (Recovery.closed _ _ (Connect.closed P H e a))).trans ?_
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨⟨-x,by rw [map_neg,hx]⟩⟩
  · rintro ⟨x⟩
    exact ⟨-x.value,by rw [map_neg,x.law,neg_neg]⟩

include h in
/-- Solvability in total degree one detects exactly the original obstruction. -/
theorem total_iff :
    Nonempty (Recovery.Object (atlas U P H).grid.total
      ((atlas U P H).compare.f 2 (residual P H e))) ↔
      Connect.defectClass P H e a = 0 :=
  (solvable U P H e a).symm.trans (marked_zero U P H h e a)



end SHIGURE.Ariadne.CellCover
