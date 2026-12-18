import Formal.SHIGURE.Part4.DeformationsObstructions.LoopUnfold

/-! # Descent of all comparisons in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]
namespace View
variable (V : View D) {x y : D.G}
open Fixed
variable [LinearOrder I] (g : Transitions D) (e : Identification D x) (d : Identification D y)

/-- The component of a comparison, expressed at the restrictions of
the original objects, recovers each restriction of the global arrow. -/
theorem unpack_comparison (f : x ⟶ y) (i : I) :
    unpack g e d (V.comparison g e d f) i = V.read (piece U i) f := by
  rw [unpack_apply,comparison_apply]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc,IsIso.hom_inv_id,Category.comp_id]

/-- Descent gives a bijection on each hom set, with no uniqueness
assumption on the identifications used at the two ends. -/
theorem bijective (h : V.Descent) : Function.Bijective (V.comparison g e d) := by
  constructor
  · intro f b he
    apply V.separated h
    intro i
    rw [← V.unpack_comparison g e d f,← V.unpack_comparison g e d b,he]
  · intro b
    obtain ⟨f,hf,_⟩ := h x y _ (unpack_match g e d b)
    refine ⟨f,Fixed.ext fun i => ?_⟩
    change component (V.comparison g e d f) i = component b i
    rw [comparison_apply,hf,unpack_apply]
    simp only [Category.assoc,IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id]

end View

end SHIGURE.Banded.Loop
