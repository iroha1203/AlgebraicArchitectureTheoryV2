import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopySimultaneous

/-! # Declaration comparison for finite copying models

Use the Chapter 4 category at the source. The descent data retain the
presentation by individual declarations so that restriction is strict.
The chart comparison below identifies each piece with the corresponding
Chapter 4 restriction.
-/

noncomputable section
namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

variable (S : Scheme.{u}) (K : DeclarationCover U)

/-- Each chart in the comparison is the named reduct, up to the original
equivalence of presentations. -/
def chart (X : Whole S U) (i : K.Index) :
    realize (((fromWhole S K).obj X).obj i) ≅
      restrictDeclarations (namesOfLE (K.subset i)) X := by
  letI := SheafBridge.isEquivalence S U
  let F := interpretation S U
  exact (eqToIso (SheafSupport.restrict_eq (K.subset i) (F.inv.obj X))).symm ≪≫
    (restrictDeclarationsFunctor S (namesOfLE (K.subset i))).mapIso
      (F.asEquivalence.counitIso.app X)

variable [Finite U.Retained]

/-- The comparison from whole structures detects finite local splitting. -/
theorem comparison_iff (X : Whole S U) :
    split (theory U) X ↔
      ∀ i, split (theory (K.piece i)) (realize (((fromWhole S K).obj X).obj i)) :=
  (split_iff K X).trans (forall_congr' fun i =>
    ⟨of_iso (chart S K X i).symm, of_iso (chart S K X i)⟩)

/-- The comparison on the full subcategories, imposing no invertibility on arrows. -/
def comparison :=
  TensorLaws.restrict (fromWhole S K) (split (theory U))
    (fun D => ∀ i, split (theory (K.piece i)) (realize (D.obj i))) (comparison_iff S K)

/-- All arrows between finite copying models are the original comparison arrows. -/
theorem comparison_map {X Y : (split (S := S) (theory U)).FullSubcategory} (f : X ⟶ Y) :
    ((comparison S K).map f).hom = (fromWhole S K).map f.hom := rfl

/-- Theorem 10.3 in the declaration direction for finite copying models. -/
theorem isEquivalence : (comparison S K).IsEquivalence := by
  letI := fromWhole_isEquivalence S K
  apply TensorLaws.restrict_isEquivalence
  intro D E e h i
  let p := Inclusion.Data.project (F := DeclFields.presheaf (SheafDecl.rules S P))
    (U := K.piece) i
  exact of_iso ((interpretation S (K.piece i)).mapIso (p.mapIso e)) (h i)

end SHIGURE.FiniteCopy
