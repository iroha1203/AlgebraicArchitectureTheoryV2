import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingData
import Mathlib.CategoryTheory.Limits.Cones

/-! # Directed declaration covers in Setting 13.1

## Implementation notes

A preorder of stages can have different indices for the same
declarations. The diagram therefore uses the given indexing order.
The smallness convention is the one of DeclarationCover. Selected
theories retain ordinary model maps on the entire retained carriers.
-/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U) [Preorder c.Index]

/-- The index order witnesses inclusions. Every pair has a common
later stage, and every declaration is already covered by c. -/
structure Filtered : Prop where
  /-- Retain a stage even for a theory with no declarations. -/
  inhabited : Nonempty c.Index
  /-- Restriction along an index arrow is actual inclusion. -/
  mono : Monotone c.piece
  /-- A common later stage allows the comparison on each intersection. -/
  later : ∀ i j : c.Index, ∃ k, i ≤ k ∧ j ≤ k

variable {c} (h : Filtered c)

/-- The actual diagram of model categories for the ordinary selected theories. -/
def diagram : c.Indexᵒᵖ ⥤ Cat.{u,u+1} :=
  h.mono.functor.op ⋙ Selected.modelPresheaf P

/-- Restriction along a stage inclusion on models and all their maps. -/
theorem restriction {i j : c.Index} (a : i ≤ j) :
    (diagram h).map (homOfLE a).op = (Selected.modelRestriction (h.mono a)).toCatHom :=
  rfl

/-- The comparison cone with the model category over the original context. -/
def cone : Limits.Cone (diagram h) where
  pt := Cat.of (Native U)
  π :=
    { app := fun i => (Selected.modelRestriction (c.subset i.unop)).toCatHom
      naturality := by
        intro i j f
        exact congrArg Functor.toCatHom
          (Selected.modelRestriction_comp (c.subset i.unop) (h.mono (leOfHom f.unop))).symm }

end SHIGURE.Fragments
