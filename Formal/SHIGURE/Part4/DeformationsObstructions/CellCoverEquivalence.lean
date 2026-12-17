import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMarked
import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverQuasi
import Formal.SHIGURE.Part4.Ariadne.CompareAllObjects

/-! # Full comparison of corrections and reidentifications in Section 12.4 -/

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

include h

/-- The comparison induces an isomorphism in the actual cohomology groups. -/
theorem iso (d : ℕ) : IsIso (homologyMap (atlas U P H).compare d) := by
  letI := quasi U P H h
  infer_instance

/-- The image class detects vanishing of the original specified class. -/
theorem marked_zero :
    marked U P H e a = 0 ↔ Connect.defectClass P H e a = 0 := by
  letI := iso U P H h 2
  rw [← marked_eq]
  exact map_eq_zero_iff _ ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)

include a in
/-- Essential surjectivity on solutions and a bijection on every set of
reidentifications, with the maps on labels supplied by degree zero. -/
theorem equivalence :
    (Recovery.compare (atlas U P H).compare (residual P H e)).IsEquivalence := by
  letI := iso U P H h 2
  exact sufficient _ (iso U P H h 0) (iso U P H h 1) inferInstance _ (Connect.closed P H e a)



end SHIGURE.Ariadne.CellCover
