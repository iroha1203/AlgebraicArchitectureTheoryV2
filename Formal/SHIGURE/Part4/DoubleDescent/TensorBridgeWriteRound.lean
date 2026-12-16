import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeWrite

/-! # Recovering the declaration fields from the tensor presentation of Setting 10.1 -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DeclarationContext.Selected
  DeclFields TensorDecl
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}
  {I J O : S.Modules}

/-- Cancellation on the source recovers a total operation or quantity. -/
private theorem recoverTotal (e : I ≅ J) (a : ULift.{u+1} (I ⟶ O)) (w : J ⟶ O)
    (hw : w = e.inv ≫ a.down) : ULift.up (e.hom ≫ w) = a := by
  rw [hw, e.hom_inv_id_assoc]

/-- Cancellation on the target recovers the inclusion of the same domain.
The value is compared on that module, including the unique map to zero for relations. -/
private theorem recoverPartial (e : I ≅ J) (a : PartialValue I O)
    (j : a.domain.obj ⟶ J) (m : Mono (j ≫ e.inv)) (v : a.domain.obj ⟶ O)
    (hj : j = a.incl ≫ e.hom) (hv : v = a.value) :
    (⟨a.domain, j ≫ e.inv, m, v⟩ : PartialValue I O) = a := by
  have ext (i : a.domain.obj ⟶ I) (hi : Mono i) (h : i = a.incl) :
      (⟨a.domain, i, hi, v⟩ : PartialValue I O) = a := by
    subst i v
    rfl
  apply ext
  rw [hj, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The coefficient presentation recovers every retained primitive of Theorem 10.3,
including both the domain inclusion and the specified value of each partial operation. -/
theorem decompose_realize (A : LocalData S U) : decompose (realize A) = A := by
  have hv : (decompose (realize A)).value = A.value := by
    funext d h
    cases d with
    | sort _ => exact PUnit.ext _ _
    | law _ => exact PUnit.ext _ _
    | total f =>
      refine recoverTotal (totalIso (realize A) ⟨f,h⟩) (A.value (.total f) h) _ ?_
      unfold realize
      exact TensorDomains.original_ofDomains_total _ _ _ _ _ _ _
    | quantity q =>
      refine recoverTotal (quantityIso (realize A) ⟨q,h⟩) (A.value (.quantity q) h) _ ?_
      unfold realize
      exact TensorDomains.original_ofDomains_quantity _ _ _ _ _ _ _
    | relation r =>
      refine recoverPartial (relationIso (realize A) ⟨r,h⟩)
        (A.value (.relation r) h) _ _ 0 ?_ ?_
      · unfold realize
        exact TensorDomains.ofDomains_inclusion _ _ _ _ _ _ _
      · exact (isZero_zero S.Modules).eq_of_tgt _ _
    | partialOp p =>
      refine recoverPartial (partialIso (realize A) ⟨p,h⟩)
        (A.value (.partialOp p) h) _ _ _ ?_ ?_
      · unfold realize
        exact TensorDomains.ofDomains_inclusion _ _ _ _ _ _ _
      · unfold realize
        exact TensorDomains.ofDomains_value _ _ _ _ _ _ _
  exact congrArg (fun v => (⟨A.carrier, v⟩ : LocalData S U)) hv

end SHIGURE.TensorBridge
