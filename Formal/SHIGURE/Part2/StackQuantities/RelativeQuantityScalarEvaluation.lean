import Formal.SHIGURE.Part2.Schemes.SymmetricAlgebraScalarHom
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAffineGenerators

/-! # Scalar evaluation of the original written quantities

The original family of quantity maps determines the actual coproduct map
and its symmetric algebra extension. On an affine chart, evaluation of
every written quantity vector is the original candidate on that chart.
No Law, residual source, or annihilation condition enters this comparison.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualScalarEvaluation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open scoped Classical
universe u

/-- The original affine coproduct comparison computes scalar evaluation before any quantity data are inserted. -/
private theorem coproduct_affine_evaluation {X : Scheme.{u}} (U : X.affineOpens)
    {J : Type u} (D : J → X.Modules) (qc : ∀ j, IsQuasiCoherentModule (D j))
    (V : J → ModuleCat.{u} Γ(X, U.1))
    (e : ∀ j, V j ≃ₗ[Γ(X, U.1)] (D j).val.obj (op U.1))
    {N : X.Modules} (q : ∀ j, D j ⟶ N) :
    ((Sigma.desc q).val.app (op U.1)).hom.comp
        ((DFinsupp.mapRange.linearEquiv e).trans
          (MinimalScheme.coproductAffineSectionsEquiv U D qc).symm).toLinearMap =
      DFinsupp.lsum (R := Γ(X, U.1)) Γ(X, U.1) (fun j => ((q j).val.app (op U.1)).hom.comp (e j).toLinearMap) := by
  apply DFinsupp.lhom_ext
  intro j x
  change (Sigma.desc q).val.app (op U.1)
      ((MinimalScheme.coproductAffineSectionsEquiv U D qc).symm
        ((DFinsupp.mapRange.linearEquiv e) (DFinsupp.single j x))) = _
  rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, DFinsupp.lsum_single]
  change (Sigma.desc q).val.app (op U.1)
      ((MinimalScheme.coproductAffineSectionsEquiv U D qc).symm
        (DirectSum.lof Γ(X, U.1) J (fun j => (D j).val.obj (op U.1)) j (e j x))) = _
  rw [MinimalScheme.coproductAffineSectionsEquiv_symm_lof U D qc]
  exact congrArg (fun f : D j ⟶ N => f.val.app (op U.1) (e j x)) (Sigma.ι_desc q j)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original arbitrary quantity family gives its actual map from the constructed quantity sheaf. -/
def quantityScalarMap (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (P.quantitySheaf valid atlas hA).module T ⟶ unitModule T.base :=
  (originalQuantityCoproductHomEquiv P T hD (unitModule T.base)).symm q

/-- Extending the original quantity family gives an actual map of its symmetric algebra to the structure algebra. -/
def quantityScalarLift (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T) ⟶
      Under.mk (𝟙 T.base.sheaf) :=
  SymmetricAlgebraSheaf.scalarLift _ (quantityScalarMap P valid atlas hA T q)

/-- The actual affine section map of the original quantity family is the original written candidate. -/
theorem quantityScalarMap_affine (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    letI := B.affineAlgebra T U
    ((quantityScalarMap P valid atlas hA T q).val.app (op U.1)).hom.comp
        (P.quantitySheafAffineEquiv valid atlas hA T c U).toLinearMap =
      originalCandidateOnChart P valid T c U q := by
  letI := B.affineAlgebra T U
  let D := fun j => originalQuantityTypeSheaf B (P.quantities.type j) T c.carriers_locallySplit
  let qc : ∀ j, IsQuasiCoherentModule (D j) := fun j =>
    originalQuantityTypeSheaf_quasiCoherent B (P.quantities.type j) T c.carriers_locallySplit
      (fun s => (valid.1.1 s).1 T)
  exact coproduct_affine_evaluation U D qc
    (fun j => (P.quantities.type j).module (B.affineCarriers T c U)
      (B.affineOperations valid.1 T c U))
    (fun j => (B.quantityTypeAffineIso valid.1 T c U (P.quantities.type j)).toLinearEquiv) q

/-- Every original written quantity vector has its original candidate value under the actual symmetric extension. -/
theorem quantityScalarLift_affine_ι (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    letI := B.affineAlgebra T U
    ∀ z : quantityModule (B.affineOperations valid.1 T c U) P.quantities,
      (quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)
        (SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) U
          (SymmetricAlgebra.ι Γ(T.base, U.1) _
            (P.quantitySheafAffineEquiv valid atlas hA T c U z))) =
        originalCandidateOnChart P valid T c U q z := by
  letI := B.affineAlgebra T U
  intro z
  rw [SymmetricAlgebraSheaf.affineSectionIso_ι]
  change (SymmetricAlgebraSheaf.scalarLift _ (quantityScalarMap P valid atlas hA T q)).right.val.app
    (op U.1) ((SymmetricAlgebraSheaf.ι _).val.app (op U.1)
      (P.quantitySheafAffineEquiv valid atlas hA T c U z)) = _
  rw [SymmetricAlgebraSheaf.scalarLift_ι_apply]
  exact LinearMap.congr_fun (quantityScalarMap_affine P valid atlas hA T c U q) z

/-- The actual affine coordinate comparison evaluates generators by the ordinary symmetric lift of the original candidate. -/
theorem quantityScalarLift_affine_coordinate_ι (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    letI := B.affineAlgebra T U
    letI : Algebra Γ(T.base, U.1)
        ((SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T)).right.val.obj
          (op U.1)) :=
      ((SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T)).hom.val.app
        (op U.1)).hom.toAlgebra
    ∀ z : quantityModule (B.affineOperations valid.1 T c U) P.quantities,
      (quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)
        (((SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U)).trans
          (SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
            (P.quantitySheaf_quasiCoherent valid atlas hA T) U))
          (SymmetricAlgebra.ι Γ(T.base, U.1) _ z)) =
      SymmetricAlgebra.lift (originalCandidateOnChart P valid T c U q)
        (SymmetricAlgebra.ι Γ(T.base, U.1) _ z) := by
  letI := B.affineAlgebra T U
  letI : Algebra Γ(T.base, U.1)
      ((SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T)).right.val.obj
        (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module T)).hom.val.app
      (op U.1)).hom.toAlgebra
  intro z
  change (quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)
      (SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
        (P.quantitySheaf_quasiCoherent valid atlas hA T) U
        (SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U)
          (SymmetricAlgebra.ι Γ(T.base, U.1) _ z))) = _
  rw [SHIGURE.symmetricMapEquiv_ι, SymmetricAlgebra.lift_ι_apply]
  exact quantityScalarLift_affine_ι P valid atlas hA T c U q z

end SHIGURE.StackQuantities.ResidualScalarEvaluation
