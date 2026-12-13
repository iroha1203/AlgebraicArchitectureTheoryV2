import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientSheaf
import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence

/-! # Evaluation of actual symmetric coefficient sections

Implementation notes: a point is inserted into the existing dual pairing.
The actual symmetric algebra universal map evaluates each homogeneous degree;
the finite coproduct and output tensor then assemble the coefficient map.
The construction uses all opens and requires neither quasi-coherence nor
finite local freeness. Evaluation is constructed, rather than supplied as
an additional field of a coefficient or a natural family.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
  SchemeDescent MinimalScheme
open scoped TensorProduct

variable {X : Scheme.{u}}

/-- The identity structure algebra has the tensor unit as underlying module, providing the scalar
target for evaluation in Proposition 7.9(3). -/
private def identityAlgebraModuleIso :
    algebraUnderlyingModule (Under.mk (𝟙 X.sheaf)) ≅ unitModule X where
  hom :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := (algebraUnderlyingModule (Under.mk (𝟙 X.sheaf))).val.obj U)
          (Y := (unitModule X).val.obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality {U V} i := by ext; rfl } }
  inv :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := (unitModule X).val.obj U)
          (Y := (algebraUnderlyingModule (Under.mk (𝟙 X.sheaf))).val.obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality {U V} i := by ext; rfl } }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

/-- On each open, the inverse right unitor tensors a section with one to insert a point into the
pairing of Proposition 7.9(3). -/
private theorem tensorRightUnit_inv_section (M : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) :
    (tensorModuleRightUnit M).inv.val.app U m =
      tensorModulePure M (unitModule X) U m (1 : X.presheaf.obj U) := by
  have h := tensorModuleRightUnit_pure M U m (1 : X.presheaf.obj U)
  rw [one_smul] at h
  calc
    (tensorModuleRightUnit M).inv.val.app U m =
        (tensorModuleRightUnit M).inv.val.app U
          ((tensorModuleRightUnit M).hom.val.app U
            (tensorModulePure M (unitModule X) U m (1 : X.presheaf.obj U))) :=
      congrArg ((tensorModuleRightUnit M).inv.val.app U) h.symm
    _ = _ := congr($((tensorModuleRightUnit M).hom_inv_id).val.app U
      (tensorModulePure M (unitModule X) U m (1 : X.presheaf.obj U)))

/-- On a pure local tensor, the dual pairing evaluates the given functional on its argument for
Proposition 7.9(3). -/
private theorem moduleDualEvaluation_section (E : X.Modules) (U : X.Opensᵒᵖ)
    (a : (dualModule E).val.obj U) (m : E.val.obj U) :
    (moduleDualEvaluation E).val.app U (tensorModulePure (dualModule E) E U a m) =
      moduleHomEval E (unitModule X) U.unop a m := by
  change (tensorModuleHomEquiv (dualModule E) E (unitModule X)
    (moduleDualEvaluation E)).app U (a ⊗ₜ[X.presheaf.obj U] m) = _
  change ((tensorModuleHomEquiv (dualModule E) E (unitModule X))
    ((tensorModuleHomEquiv (dualModule E) E (unitModule X)).symm
      ((moduleHomPresheafHomEquiv E (unitModule X) (dualModule E)).symm
        (𝟙 (dualModule E).val)))).app U (a ⊗ₜ[X.presheaf.obj U] m) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Insert the original module-valued point into the actual dual evaluation pairing. -/
def dualEvaluateAtPoint (E : X.Modules) (x : unitModule X ⟶ E) :
    dualModule E ⟶ unitModule X :=
  (tensorModuleRightUnit (dualModule E)).inv ≫
    tensorModuleMap (𝟙 (dualModule E)) x ≫ moduleDualEvaluation E

/-- The functional on every open is the actual local dual applied to the original point section. -/
theorem dualEvaluateAtPoint_section (E : X.Modules) (x : unitModule X ⟶ E)
    (U : X.Opensᵒᵖ) (a : (dualModule E).val.obj U) :
    (dualEvaluateAtPoint E x).val.app U a =
      moduleHomEval E (unitModule X) U.unop a
        (x.val.app U (1 : X.presheaf.obj U)) := by
  change (moduleDualEvaluation E).val.app U
    ((tensorModuleMap (𝟙 (dualModule E)) x).val.app U
      ((tensorModuleRightUnit (dualModule E)).inv.val.app U a)) = _
  rw [tensorRightUnit_inv_section, tensorModuleMap_pure]
  exact moduleDualEvaluation_section E U a (x.val.app U (1 : X.presheaf.obj U))

/-- Evaluate one actual homogeneous dual degree at the same original point. -/
def symmetricDegreeEvaluateAtPoint (E : X.Modules) (x : unitModule X ⟶ E) (n : ℕ) :
    symmetricDegreeSheaf (dualModule E) n ⟶ unitModule X :=
  symmetricDegreeEvaluate (dualModule E) (Under.mk (𝟙 X.sheaf))
    (dualEvaluateAtPoint E x ≫ identityAlgebraModuleIso.inv) n ≫ identityAlgebraModuleIso.hom

/-- Every pure symmetric dual section evaluates as the product of its actual local dual values. -/
theorem symmetricDegreeEvaluateAtPoint_pure (E : X.Modules) (x : unitModule X ⟶ E)
    (n : ℕ) (U : X.Opensᵒᵖ)
    (a : ULift.{u} (Fin n) → (dualModule E).val.obj U) :
    (symmetricDegreeEvaluateAtPoint E x n).val.app U (symmetricDegreePure (dualModule E) n U a) =
      ∏ i, (show X.presheaf.obj U from moduleHomEval E (unitModule X) U.unop (a i)
        (x.val.app U (1 : X.presheaf.obj U))) := by
  change (symmetricDegreeEvaluate (dualModule E) (Under.mk (𝟙 X.sheaf))
    (dualEvaluateAtPoint E x ≫ identityAlgebraModuleIso.inv) n).val.app U
      (symmetricDegreePure (dualModule E) n U a) = _
  rw [symmetricDegreeEvaluate_pure]
  change (∏ i, (show X.presheaf.obj U from (dualEvaluateAtPoint E x).val.app U (a i))) = _
  apply Finset.prod_congr rfl
  intro i _
  exact dualEvaluateAtPoint_section E x U (a i)

/-- The finite coproduct evaluates every original degree by its actual symmetric evaluation. -/
def boundedSymmetricDualEvaluateAtPoint (E : X.Modules) (d : ℕ)
    (x : unitModule X ⟶ E) : boundedSymmetricDualSheaf E d ⟶ unitModule X :=
  Sigma.desc (fun i : ULift.{u} (Fin (d + 1)) => symmetricDegreeEvaluateAtPoint E x i.down.val)

/-- Each original degree inclusion keeps its designated evaluation map. -/
@[simp] theorem boundedSymmetricDualEvaluateAtPoint_inclusion (E : X.Modules) (d : ℕ)
    (x : unitModule X ⟶ E) (i : Fin (d + 1)) :
    symmetricDegreeBoundedInclusion E d i ≫ boundedSymmetricDualEvaluateAtPoint E d x =
      symmetricDegreeEvaluateAtPoint E x i.val := Sigma.ι_desc _ _

/-- An actual coefficient sheaf maps to the output by dual evaluation and the tensor right unit. -/
def coefficientEvaluationMap (E F : X.Modules) (d : ℕ) (x : unitModule X ⟶ E) :
    symmetricCoefficientSheaf E F d ⟶ F :=
  tensorModuleMap (𝟙 F) (boundedSymmetricDualEvaluateAtPoint E d x) ≫
    (tensorModuleRightUnit F).hom

/-- Evaluation of an actual coefficient section at an actual point, on the same scheme. -/
def coefficientEvaluateAtPoint (E F : X.Modules) (d : ℕ)
    (c : unitModule X ⟶ symmetricCoefficientSheaf E F d) (x : unitModule X ⟶ E) :
    unitModule X ⟶ F := c ≫ coefficientEvaluationMap E F d x

/-- The section-valued evaluation uses precisely the original coefficient section and evaluation map. -/
@[simp] theorem coefficientEvaluateAtPoint_section (E F : X.Modules) (d : ℕ)
    (c : unitModule X ⟶ symmetricCoefficientSheaf E F d) (x : unitModule X ⟶ E)
    (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) :
    (coefficientEvaluateAtPoint E F d c x).val.app U r =
      (coefficientEvaluationMap E F d x).val.app U (c.val.app U r) := rfl

/-- Pure output-valued coefficients evaluate to the product of actual dual values times that output. -/
theorem coefficientEvaluationMap_pure (E F : X.Modules) (d : ℕ)
    (x : unitModule X ⟶ E) (i : Fin (d + 1)) (U : X.Opensᵒᵖ)
    (y : F.val.obj U) (a : ULift.{u} (Fin i.val) → (dualModule E).val.obj U) :
    (coefficientEvaluationMap E F d x).val.app U (symmetricCoefficientPure E F d i U y a) =
      (∏ k, (show X.presheaf.obj U from moduleHomEval E (unitModule X) U.unop (a k)
        (x.val.app U (1 : X.presheaf.obj U)))) • y := by
  change (tensorModuleRightUnit F).hom.val.app U
    ((tensorModuleMap (𝟙 F) (boundedSymmetricDualEvaluateAtPoint E d x)).val.app U
      (tensorModulePure F (boundedSymmetricDualSheaf E d) U y
        ((symmetricDegreeBoundedInclusion E d i).val.app U
          (symmetricDegreePure (dualModule E) i.val U a)))) = _
  rw [tensorModuleMap_pure]
  change (tensorModuleRightUnit F).hom.val.app U
    (tensorModulePure F (unitModule X) U y
      ((boundedSymmetricDualEvaluateAtPoint E d x).val.app U
        ((symmetricDegreeBoundedInclusion E d i).val.app U
          (symmetricDegreePure (dualModule E) i.val U a)))) = _
  have h := congr($(boundedSymmetricDualEvaluateAtPoint_inclusion E d x i).val.app U
    (symmetricDegreePure (dualModule E) i.val U a))
  change (boundedSymmetricDualEvaluateAtPoint E d x).val.app U
    ((symmetricDegreeBoundedInclusion E d i).val.app U
      (symmetricDegreePure (dualModule E) i.val U a)) = _ at h
  rw [h, symmetricDegreeEvaluateAtPoint_pure, tensorModuleRightUnit_pure]

/-- The coordinate functional of the actual structure line is the compatible family of identity maps. -/
def unitCoordinateFunctional (U : X.Opensᵒᵖ) : (dualModule (unitModule X)).val.obj U :=
  ⟨fun _ => LinearMap.id, by intro V W i m; rfl⟩

/-- The actual coordinate functional evaluates every local scalar unchanged. -/
@[simp] theorem unitCoordinateFunctional_eval (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) :
    moduleHomEval (unitModule X) (unitModule X) U.unop (unitCoordinateFunctional U) r = r := rfl

/-- On every open of every scheme, the actual degree-two coordinate coefficient evaluates to x squared. -/
theorem coefficientEvaluationMap_square (x : unitModule X ⟶ unitModule X) (U : X.Opensᵒᵖ) :
    (coefficientEvaluationMap (unitModule X) (unitModule X) 2 x).val.app U
      (symmetricCoefficientPure (unitModule X) (unitModule X) 2 ⟨2, by decide⟩ U
        (1 : X.presheaf.obj U) (fun _ => unitCoordinateFunctional U)) =
      (show X.presheaf.obj U from x.val.app U (1 : X.presheaf.obj U)) ^ 2 := by
  rw [coefficientEvaluationMap_pure]
  simp only [unitCoordinateFunctional_eval, Finset.prod_const, Finset.card_univ,
    Fintype.card_ulift, Fintype.card_fin]
  change (((show X.presheaf.obj U from x.val.app U (1 : X.presheaf.obj U)) ^ 2 :
      X.presheaf.obj U) * (1 : X.presheaf.obj U) : X.presheaf.obj U) =
    ((show X.presheaf.obj U from x.val.app U (1 : X.presheaf.obj U)) ^ 2 : X.presheaf.obj U)
  exact mul_one _

end SHIGURE.PolynomialRealizations
