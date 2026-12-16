import Formal.SHIGURE.Part4.DoubleDescent.CopyReadTransition
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportRestriction
import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectEffective

/-!
# A family of splittings on a common coefficient chart in Section 10.1

## Implementation notes

We retain the actual native models in the category of Chapter 3. The two
local copies on a common context are compared through the very same
reduct of the assembled sheaf structure. Thus their cocycle can be proved
before asking for simultaneous constancy of the transition tables.
-/

noncomputable section
namespace SHIGURE.CopyGlue
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- Splittings of all the pieces over the current coefficient scheme.
A single native interpretation on the union is not part of these data. -/
structure Frames (K : DeclarationCover U) (A : LocalData S U) where
  /-- One native model per patch. -/
  model (i : K.Index) : Models (K.piece i)
  /-- Identify its copy with the actual restricted sheaf interpretation. -/
  chart (i : K.Index) : copied S (model i) ≅
    realize ((DeclFields.res (SheafDecl.rules S P) (K.subset i)).obj A)

variable (D : Frames K A) {i j : K.Index}

/-- Restrict a splitting to a smaller context, using the Chapter 4 comparison. -/
def patch (i : K.Index) (a : W ≤ K.piece i) :
    restrictDeclarations (namesOfLE a) (copied S (D.model i)) ≅
    realize ((DeclFields.res (SheafDecl.rules S P)
      (a.trans (show K.piece i ≤ U from K.subset i))).obj A) :=
  (restrictDeclarationsFunctor S (namesOfLE a)).mapIso (D.chart i) ≪≫
    eqToIso (SheafSupport.restrict_eq a ((DeclFields.res (SheafDecl.rules S P) (K.subset i)).obj A))

/-- On every retained sort this is the original chart arrow. -/
theorem patch_onSort (a : W ≤ K.piece i) (s : SortName W) :
    (patch D i a).hom.onSort s = (D.chart i).hom.onSort (includeSort a s) := by
  change (D.chart i).hom.onSort (includeSort a s) ≫
    (eqToHom (SheafSupport.restrict_eq a ((DeclFields.res (SheafDecl.rules S P) (K.subset i)).obj A))).onSort s = _
  rw [SheafSupport.restrict_onSort]
  exact Category.comp_id _

/-- Compare the two copies through the common sheaf interpretation. -/
def overlap (i j : K.Index) (a : W ≤ K.piece i) (b : W ≤ K.piece j) :
    restrictDeclarations (namesOfLE b) (copied S (D.model j)) ≅
    restrictDeclarations (namesOfLE a) (copied S (D.model i)) :=
  patch D j b ≪≫ (patch D i a).symm

/-- Transition of the native models at the chosen point. -/
def step (x : S) (i j : K.Index) (a : W ≤ K.piece i) (b : W ≤ K.piece j) :
    (D.model j).restrict b ≅ (D.model i).restrict a :=
  CopyRead.transition x (overlap D i j a b)

end SHIGURE.CopyGlue
