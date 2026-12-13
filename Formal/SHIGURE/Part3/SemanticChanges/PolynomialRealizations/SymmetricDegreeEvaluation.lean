import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeInclusion

/-! # Evaluation of actual symmetric degree sheaves

The map is the canonical inclusion followed by the existing free algebra
extension. Pure products are evaluated in the actual target algebra sheaf.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X : Scheme.{u}}

/-- Evaluate a sheafification adjoint on a unit section to compute the image of a pure degree
product in Proposition 7.9(3). -/
private theorem moduleSheafification_apply (P : X.PresheafOfModules)
    (N : X.Modules)
    (f : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P ⟶ N)
    (U : X.Opensᵒᵖ) (x : P.obj U) :
    (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val) f).app U x =
      f.val.app U
        ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)
          (𝟙 ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P))).app U x) := rfl

/-- The degree inclusion sends each actual pure section to the original algebra product. -/
theorem symmetricDegreeInclusion_pure (M : X.Modules) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : ULift.{u} (Fin n) → M.val.obj U) :
    (symmetricDegreeInclusion M n).val.app U (symmetricDegreePure M n U x) =
      (toSheafify (Opens.grothendieckTopology X)
        (SymmetricAlgebraSheaf.presheaf M)).app U
          (∏ i, SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) (x i)) := by
  have h := congrArg (fun f => f.app U
    (⟨∏ i, SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) (x i),
      ⟨SymmetricPower.tprod _ x, symPowerToAlgebra_tprod _ _ n x⟩⟩ :
      (symmetricDegreePresheaf M n).obj U)) (symmetricDegreeInclusion_restrict M n)
  rw [show symmetricDegreeSheafHomEquiv M n _ (symmetricDegreeInclusion M n) =
      PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)
        (symmetricDegreeInclusion M n) from rfl] at h
  dsimp only at h
  exact (moduleSheafification_apply (symmetricDegreePresheaf M n) _
    (symmetricDegreeInclusion M n) U _).symm.trans h

/-- Evaluate the true degree sheaf through the universal symmetric algebra map. -/
def symmetricDegreeEvaluate (M : X.Modules) (C : Under X.sheaf)
    (f : M ⟶ algebraUnderlyingModule C) (n : ℕ) :
    symmetricDegreeSheaf M n ⟶ algebraUnderlyingModule C :=
  symmetricDegreeInclusion M n ≫
    (algebraUnderlyingFunctor X).map (SymmetricAlgebraSheaf.lift M C f)

/-- Pure products evaluate to the product of their actual local images. -/
theorem symmetricDegreeEvaluate_pure (M : X.Modules) (C : Under X.sheaf)
    (f : M ⟶ algebraUnderlyingModule C) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : ULift.{u} (Fin n) → M.val.obj U) :
    (symmetricDegreeEvaluate M C f n).val.app U (symmetricDegreePure M n U x) =
      ∏ i, (show C.right.val.obj U from f.val.app U (x i)) := by
  change ((SymmetricAlgebraSheaf.lift M C f).right.val.app U).hom
    ((symmetricDegreeInclusion M n).val.app U (symmetricDegreePure M n U x)) = _
  rw [symmetricDegreeInclusion_pure, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact SymmetricAlgebraSheaf.lift_ι_apply M C f U (x i)

/-- The actual degree-two section evaluates quadratically on every open of every scheme. -/
theorem symmetricDegreeEvaluate_square (M : X.Modules) (C : Under X.sheaf)
    (f : M ⟶ algebraUnderlyingModule C) (U : X.Opensᵒᵖ) (x : M.val.obj U) :
    (symmetricDegreeEvaluate M C f 2).val.app U
      (symmetricDegreePure M 2 U (fun _ => x)) = (show C.right.val.obj U from f.val.app U x) ^ 2 := by
  rw [symmetricDegreeEvaluate_pure]
  simp

end SHIGURE.PolynomialRealizations
