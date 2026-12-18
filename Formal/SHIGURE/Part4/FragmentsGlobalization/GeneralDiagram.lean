import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentLimit
import Mathlib.CategoryTheory.Filtered.Basic

/-! # Filtered indexing categories for Setting 13.1

## Implementation notes

Different arrows can induce the same declaration inclusion. We
distinguish the original category from its reachability preorder so
that local solution sets can still have different transitions. Only
the model restriction functors are determined by the inclusions.
-/

noncomputable section
namespace SHIGURE.Fragments.General
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index]

/-- Every arrow witnesses an inclusion, separately for parallel arrows. -/
structure Inclusions (c : DeclarationCover U) [Category.{z} c.Index] : Prop where
  /-- The model maps are determined by these inclusions. -/
  along {i j : c.Index} : (i ⟶ j) → c.piece i ≤ c.piece j

variable (h : Inclusions c)

/-- The original filtered indexing category maps to the declaration order. -/
def pieces : c.Index ⥤ DeclarationContext P where
  obj := c.piece
  map f := homOfLE (h.along f)

/-- No quotient of the indexing category in the statement of (13.1). -/
def models : c.Indexᵒᵖ ⥤ Cat.{u,u+1} :=
  (pieces h).op ⋙ Selected.modelPresheaf P

/-- The restriction comparison over the given category. -/
def canonical : Limits.Cone (models h) where
  pt := Cat.of (Native U)
  π :=
    { app := fun i => (Selected.modelRestriction (c.subset i.unop)).toCatHom
      naturality := by
        intro i j f
        exact congrArg Functor.toCatHom
          (Selected.modelRestriction_comp (c.subset i.unop) (h.along f.unop)).symm }

/-- Model restriction along parallel arrows is literally the same functor. -/
theorem parallel {i j : c.Index} (f g : i ⟶ j) :
    (models h).map f.op = (models h).map g.op := rfl

end SHIGURE.Fragments.General
