import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStages

/-! # Reading a cone of native model categories in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} (s : Limits.Cone (diagram h))

/-- The component functor of a candidate cone. -/
def leg (i : c.Index) : s.pt ⥤ Native (c.piece i) :=
  (s.π.app (op i)).toFunctor

/-- Cone equations are exact equalities of functors including all maps. -/
theorem later {i j : c.Index} (a : i ≤ j) :
    leg s j ⋙ Selected.modelRestriction (h.mono a) = leg s i :=
  congrArg Cat.Hom.toFunctor (s.w (homOfLE a).op)

/-- Restriction to a smaller common context is independent of the
chosen stage by factoring through a common upper stage. -/
theorem component_eq (i j : c.Index) {W : DeclarationContext P}
    (p : W ≤ c.piece i) (q : W ≤ c.piece j) :
    leg s i ⋙ Selected.modelRestriction p = leg s j ⋙ Selected.modelRestriction q := by
  obtain ⟨m,a,b⟩ := h.later i j
  rw [← later s a, ← later s b, Functor.assoc, Functor.assoc,
    Selected.modelRestriction_comp, Selected.modelRestriction_comp]

end SHIGURE.Fragments
