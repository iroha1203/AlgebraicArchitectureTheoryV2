import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFunctor
import Mathlib.CategoryTheory.Equivalence

/-! # Equivalence with the global groupoid in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]
open Fixed
namespace View
variable (V : View D) [LinearOrder I] (g : Transitions D) (s : Choices D)

omit [Groupoid D.G] in
/-- The coherent correction determined by a given realization agrees
with the original correction. -/
theorem realize_eq (x : Fixed g) {y : D.G} (e : Identification D y)
    (he : e.induced = x.edges) : induced g e = x := by
  apply Subtype.ext
  apply (correct g).injective
  exact (edges_induced e).trans he

/-- Gluing of objects gives essential surjectivity for any choice of
identifications at the objects of the global groupoid. -/
theorem essential (h : Effective D) : (V.functor g s).EssSurj where
  mem_essImage x := by
    obtain ⟨y,e,he⟩ := h x.edges x.coherent
    let z : Global D := ⟨y,⟨e⟩⟩
    exact ⟨z,⟨(changeIso (s z) e g) ≪≫ eqToIso (realize_eq g x e he)⟩⟩

/-- Effective descent of objects and descent of arrows identify
the two groupoids of Proposition 12.18. -/
def equivalence (h : Effective D) (a : V.Descent) : Global D ≌ Fixed g := by
  letI := V.full g s a
  letI := V.faithful g s a
  letI := V.essential g s h
  letI : (V.functor g s).IsEquivalence := {}
  exact (V.functor g s).asEquivalence

end View

end SHIGURE.Banded.Loop
