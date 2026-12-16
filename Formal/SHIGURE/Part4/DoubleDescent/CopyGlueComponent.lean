import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueChart

/-! # Pointwise description of the native transition in Section 10.1 -/

noncomputable section
namespace SHIGURE.CopyGlue
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

variable (D : Frames K A) {i j : K.Index}

/-- Uniqueness of a two-sided inverse without changing carrier names. -/
private theorem cancel {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y} {h : Y ⟶ X}
    (e : f ≫ h = 𝟙 X) (d : h ≫ g = 𝟙 Y) : f = g := by
  rw [← Category.comp_id f, ← d, ← Category.assoc, e, Category.id_comp]

/-- Inverse components of a splitting are preserved by restriction as well. -/
theorem patch_inv_onSort (a : W ≤ K.piece i) (s : SortName W) :
    (patch D i a).inv.onSort s = (D.chart i).inv.onSort (includeSort a s) := by
  have e : (patch D i a).inv.onSort s ≫ (D.chart i).hom.onSort (includeSort a s) =
      𝟙 _ := by
    rw [← patch_onSort D a s]
    exact congrFun (congrArg SheafStructure.Hom.onSort (patch D i a).inv_hom_id) s
  have f : (D.chart i).hom.onSort (includeSort a s) ≫ (D.chart i).inv.onSort (includeSort a s) =
      𝟙 _ := congrFun (congrArg SheafStructure.Hom.onSort (D.chart i).hom_inv_id) _
  exact cancel e f

/-- Each transition table is read on the original carriers, independently of
the intermediate context used to access the shared sort. -/
theorem step_component (x : S) (a : W ≤ K.piece i) (b : W ≤ K.piece j) (s : SortName W)
    (z : (D.model j).obj.carrier s.val) :
    Inclusion.Native.component (a := b) (b := a) (A := D.model j) (B := D.model i)
      (step D x i j a b).hom s.val s.property z =
      ConstSplit.read ((D.chart j).hom.onSort (includeSort b s) ≫
        (D.chart i).inv.onSort (includeSort a s)) x z := by
  refine (between_component (a := b) (b := a) (A := D.model j) (B := D.model i)
    x (overlap D i j a b).hom s z).trans ?_
  change ConstSplit.read ((patch D j b).hom.onSort s ≫ (patch D i a).inv.onSort s) x z = _
  rw [patch_onSort, patch_inv_onSort]

end SHIGURE.CopyGlue
