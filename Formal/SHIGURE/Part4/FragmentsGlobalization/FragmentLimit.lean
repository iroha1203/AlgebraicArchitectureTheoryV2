import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentUnique
import Mathlib.CategoryTheory.Limits.IsLimit

/-! # The strict inverse limit of the full model categories in Theorem 13.2

## Implementation notes

The ambient universe of objects can be larger than the arrow universe.
The explicit construction avoids a small-category limit instance and
keeps both composites literal identities. The same proof applies to
arbitrary directed declaration covers, including infinite pieces.
-/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} (s : Limits.Cone (diagram h))

/-- Glue a candidate cone of functors, including its action on maps. -/
def recover : s.pt ⥤ Native U := assemble s ⋙ c.ordinaryGlue

/-- Every restriction recovers the original cone functor on the nose. -/
theorem recover_at (i : c.Index) :
    recover s ⋙ Selected.modelRestriction (c.subset i) = leg s i := by
  rw [← c.ordinaryRead_project i, ← CategoryTheory.Functor.assoc,
    recover, CategoryTheory.Functor.assoc (assemble s) c.ordinaryGlue c.ordinaryRead, c.ordinaryGlue_comp_read,
    CategoryTheory.Functor.comp_id, assemble_project]

/-- Equation (13.1) is universal in Cat. -/
def limit (h : Filtered c) : Limits.IsLimit (cone h) where
  lift t := (recover t).toCatHom
  fac t i := congrArg CategoryTheory.Functor.toCatHom (recover_at t i.unop)
  uniq t F e := congrArg CategoryTheory.Functor.toCatHom (unique t F.toFunctor
    (fun i => congrArg Cat.Hom.toFunctor (e (op i))))

/-- The comparison with any chosen strict limit is an isomorphism. -/
def comparison (p : Limits.IsLimit s) : Cat.of (Native U) ≅ s.pt :=
  (limit h).conePointUniqueUpToIso p

/-- This isomorphism implements the prescribed restriction functors. -/
theorem comparison_at (p : Limits.IsLimit s) (i : c.Index) :
    (comparison s p).hom ≫ s.π.app (op i) =
      (Selected.modelRestriction (c.subset i)).toCatHom :=
  (limit h).conePointUniqueUpToIso_hom_comp p (op i)

end SHIGURE.Fragments
