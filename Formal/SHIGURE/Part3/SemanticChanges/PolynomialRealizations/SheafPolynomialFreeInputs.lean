import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalStructures
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSheafLinearMatrices
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientAffineEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputFiniteness
import Formal.SHIGURE.Part2.Marked.SheafChartComparison

/-! # Standard coordinates of actual finite free polynomial inputs

The scalar input coordinates retain the original typed positions, including
repeated sorts and empty contexts. The actual finite coproduct is evaluated
through the same product comparison used by its point projections.

## Implementation notes

The coordinate equivalence uses existing module-sheaf product sections and
named free sections, followed by dependent currying. Standard bases are
transported through this equivalence, rather than separately constructed.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open scoped Matrix

variable {sig : Signature.{u}}

/-- The named standard basis of the actual finite free carrier on any open. -/
def freePolynomialCarrierBasis (X : Scheme.{u}) (U : X.Opens) (n : ℕ) :
    Module.Basis (Fin n) Γ(X, U)
      ((RealizationFamilies.Marked.freeModuleSheaf X n).val.obj (op U)) :=
  (Pi.basisFun Γ(X, U) (Fin n)).map (freeModuleSheafSectionsEquiv X U n).symm

/-- Actual free input sections have one scalar coordinate per original typed variable coordinate. -/
def freePolynomialInputSectionsEquiv (X : Scheme.{u}) (U : X.Opens)
    (rank : sig.SortType → ℕ) (Γ : List sig.SortType) :
    (polynomialInputModule (fun s => RealizationFamilies.Marked.freeModuleSheaf X (rank s)) Γ).val.obj
        (op U) ≃ₗ[Γ(X, U)] (InputCoordinate rank Γ → Γ(X, U)) := by
  let A : (Σ s, Var Γ s) → X.Modules :=
    fun p => RealizationFamilies.Marked.freeModuleSheaf X (rank p.1)
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  let evaluation : X.Modules ⥤ ModuleCat Γ(X, U) :=
    SheafOfModules.evaluation X.ringCatSheaf (op U)
  exact ((evaluation.mapIso (biproductIso A).symm).toLinearEquiv.trans
    (productSectionsEquiv U A)).trans
      ((LinearEquiv.piCongrRight (fun p => freeModuleSheafSectionsEquiv X U (rank p.1))).trans
        (LinearEquiv.piCurry Γ(X, U)
          (fun (p : (Σ s, Var Γ s)) (_ : Fin (rank p.1)) => Γ(X, U))).symm)

/-- Each scalar input coordinate reads the original native coproduct projection and named free coordinate. -/
theorem freePolynomialInputSectionsEquiv_apply (X : Scheme.{u}) (U : X.Opens)
    (rank : sig.SortType → ℕ) (Γ : List sig.SortType)
    (x : (polynomialInputModule
      (fun s => RealizationFamilies.Marked.freeModuleSheaf X (rank s)) Γ).val.obj (op U))
    {s : sig.SortType} (v : Var Γ s) (j : Fin (rank s)) :
    freePolynomialInputSectionsEquiv X U rank Γ x ⟨⟨s, v⟩, j⟩ =
      freeModuleSheafSectionsEquiv X U (rank s)
        ((inputCoproductProjection
          (fun p : (Σ s, Var Γ s) => RealizationFamilies.Marked.freeModuleSheaf X (rank p.1))
          ⟨s, v⟩).val.app (op U) x) j :=
  rfl

/-- The standard basis of the actual free input is indexed by the full typed scalar coordinates. -/
def freePolynomialInputBasis (X : Scheme.{u}) (U : X.Opens)
    (rank : sig.SortType → ℕ) (Γ : List sig.SortType) :
    Module.Basis (InputCoordinate rank Γ) Γ(X, U)
      ((polynomialInputModule
        (fun s => RealizationFamilies.Marked.freeModuleSheaf X (rank s)) Γ).val.obj (op U)) :=
  (Pi.basisFun Γ(X, U) (InputCoordinate rank Γ)).map
    (freePolynomialInputSectionsEquiv X U rank Γ).symm

/-- The standard carrier basis reads precisely the original named free sections. -/
theorem freePolynomialCarrierBasis_equivFun (X : Scheme.{u}) (U : X.Opens) (n : ℕ) :
    (freePolynomialCarrierBasis X U n).equivFun = freeModuleSheafSectionsEquiv X U n := by
  rw [freePolynomialCarrierBasis, Module.Basis.map_equivFun, Pi.basisFun_equivFun]
  rfl

/-- The full typed input basis reads precisely the actual finite-input coordinate equivalence. -/
theorem freePolynomialInputBasis_equivFun (X : Scheme.{u}) (U : X.Opens)
    (rank : sig.SortType → ℕ) (Γ : List sig.SortType) :
    (freePolynomialInputBasis X U rank Γ).equivFun =
      freePolynomialInputSectionsEquiv X U rank Γ := by
  rw [freePolynomialInputBasis, Module.Basis.map_equivFun, Pi.basisFun_equivFun]
  rfl

/-- Every rectangular matrix entry of an actual sheaf map pulls by the actual affine section-ring map. -/
theorem affinePolynomialModuleMap_matrix_entry {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E F : X.Modules} (H : E ⟶ F) (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    (bE : Module.Basis ι (X.presheaf.obj (op U.1)) (E.val.obj (op U.1)))
    (bF : Module.Basis κ (X.presheaf.obj (op U.1)) (F.val.obj (op U.1))) (i : κ) (j : ι) : by
    classical
    exact LinearMap.toMatrix (coefficientAffinePullbackBasis f E hE U V inside bE)
        (coefficientAffinePullbackBasis f F hF U V inside bF)
        ((((Scheme.Modules.pullback f).map H).val.app (op V.1)).hom) i j =
      (f.appLE U.1 V.1 inside).hom
        (LinearMap.toMatrix bE bF ((H.val.app (op U.1)).hom) i j) := by
  classical
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change (coefficientAffinePullbackBasis f F hF U V inside bF).equivFun
      (((Scheme.Modules.pullback f).map H).val.app (op V.1)
        (coefficientAffinePullbackBasis f E hE U V inside bE j)) i =
    (f.appLE U.1 V.1 inside).hom (bF.equivFun (H.val.app (op U.1) (bE j)) i)
  rw [coefficientAffinePullbackBasis_apply, affinePullbackSectionsMap_naturality,
    coefficientAffinePullbackBasis_unit]

/-- On every chart algebra, an arbitrary sheaf map evaluates by its scalar-extended rectangular matrix. -/
theorem affinePolynomialModuleMap_point {X : Scheme.{u}} {E F : X.Modules}
    (H : E ⟶ F) (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F)
    (U : X.affineOpens) {ι κ : Type u} [Fintype ι] [Fintype κ]
    (bE : Module.Basis ι (X.presheaf.obj (op U.1)) (E.val.obj (op U.1)))
    (bF : Module.Basis κ (X.presheaf.obj (op U.1)) (F.val.obj (op U.1)))
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op U.1)) S]
    (x : ModulePoint E (sheafAffineAlgebraTest U S)) : by
    classical
    exact sheafAffineAlgebraPointEquiv F hF U bF S
        (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest U S)).map H) =
      (LinearMap.toMatrix bE bF ((H.val.app (op U.1)).hom)).map
          (algebraMap (X.presheaf.obj (op U.1)) S) *ᵥ
        sheafAffineAlgebraPointEquiv E hE U bE S x := by
  classical
  let g := sheafAffineAlgebraTest U S
  let V : (Spec (.of S)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have inside : V.1 ≤ g ⁻¹ᵁ U.1 := coefficientAffineAlgebraTest_inside U S
  let bE' := coefficientAffinePullbackBasis g E hE U V inside bE
  let bF' := coefficientAffinePullbackBasis g F hF U V inside bF
  let xTop := modulePointTopEquiv E g x
  let hMap := (((Scheme.Modules.pullback g).map H).val.app (op V.1)).hom
  have matrixAction := LinearMap.toMatrix_mulVec_repr bE' bF' hMap xTop
  funext i
  change (Scheme.ΓSpecIso (.of S)).hom (bF'.equivFun (hMap xTop) i) =
    ∑ j, algebraMap (X.presheaf.obj (op U.1)) S
      (LinearMap.toMatrix bE bF ((H.val.app (op U.1)).hom) i j) *
      (Scheme.ΓSpecIso (.of S)).hom (bE'.equivFun xTop j)
  simp only [Module.Basis.equivFun_apply]
  rw [← congrFun matrixAction i]
  change (Scheme.ΓSpecIso (.of S)).hom
      (∑ j, LinearMap.toMatrix bE' bF' hMap i j * bE'.repr xTop j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, affinePolynomialModuleMap_matrix_entry g H hE hF U V inside bE bF i j,
    coefficientAffineAlgebraTest_scalar]

/-- The named standard bases give exactly the established matrix of the whole free-sheaf map. -/
theorem freePolynomialCarrierBasis_matrix (X : Scheme.{u}) (m n : ℕ)
    (H : RealizationFamilies.Marked.freeModuleSheaf X m ⟶
      RealizationFamilies.Marked.freeModuleSheaf X n) : by
    classical
    exact LinearMap.toMatrix (freePolynomialCarrierBasis X ⊤ m) (freePolynomialCarrierBasis X ⊤ n)
      ((H.val.app (op ⊤)).hom) = freeSheafLinearMapMatrixEquiv X m n H := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (freePolynomialCarrierBasis X ⊤ n).equivFun
      (H.val.app (op ⊤) (freePolynomialCarrierBasis X ⊤ m j)) i = _
  rw [freePolynomialCarrierBasis_equivFun]
  simp only [freePolynomialCarrierBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  exact (freeSheafLinearMapMatrix_globalBasis X m n H i j).symm

/-- Lift the finite coordinate index to the universe of all coefficient-algebra tests. -/
def freePolynomialCarrierLiftedBasis (X : Scheme.{u}) (U : X.Opens) (n : ℕ) :
    Module.Basis (ULift.{u} (Fin n)) (X.presheaf.obj (op U))
      ((RealizationFamilies.Marked.freeModuleSheaf X n).val.obj (op U)) :=
  (freePolynomialCarrierBasis X U n).reindex Equiv.ulift.symm

/-- Lifted free coordinates read the same original rectangular matrix at their original finite indices. -/
theorem freePolynomialCarrierLiftedBasis_matrix (X : Scheme.{u}) (m n : ℕ)
    (H : RealizationFamilies.Marked.freeModuleSheaf X m ⟶
      RealizationFamilies.Marked.freeModuleSheaf X n) : by
    classical
    exact LinearMap.toMatrix (freePolynomialCarrierLiftedBasis X ⊤ m)
      (freePolynomialCarrierLiftedBasis X ⊤ n) ((H.val.app (op ⊤)).hom) =
        fun i j => freeSheafLinearMapMatrixEquiv X m n H i.down j.down := by
  classical
  ext i j
  simpa only [freePolynomialCarrierLiftedBasis, LinearMap.toMatrix_apply,
    Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply] using
      congrFun (congrFun (freePolynomialCarrierBasis_matrix X m n H) i.down) j.down

/-- Every chart algebra evaluates every original rectangular free-sheaf map by the same matrix. -/
theorem freeSheafLinearMapMatrix_affinePoint (X : Scheme.{u}) [IsAffine X] (m n : ℕ)
    (H : RealizationFamilies.Marked.freeModuleSheaf X m ⟶
      RealizationFamilies.Marked.freeModuleSheaf X n)
    (S : Type u) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S]
    (x : ModulePoint (RealizationFamilies.Marked.freeModuleSheaf X m)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) :
    sheafAffineAlgebraPointEquiv (ι := ULift.{u} (Fin n))
        (RealizationFamilies.Marked.freeModuleSheaf X n)
        (RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X n).1.quasiCoherent
        ⟨⊤, isAffineOpen_top X⟩ (freePolynomialCarrierLiftedBasis X ⊤ n) S
        (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).map H) =
      (fun (i : ULift.{u} (Fin n)) (j : ULift.{u} (Fin m)) =>
        algebraMap (X.presheaf.obj (op ⊤)) S
          (freeSheafLinearMapMatrixEquiv X m n H i.down j.down)) *ᵥ
        sheafAffineAlgebraPointEquiv (ι := ULift.{u} (Fin m))
          (RealizationFamilies.Marked.freeModuleSheaf X m)
          (RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X m).1.quasiCoherent
          ⟨⊤, isAffineOpen_top X⟩ (freePolynomialCarrierLiftedBasis X ⊤ m) S x := by
  classical
  have normalizedNativeEntry (i : ULift.{u} (Fin n)) (j : ULift.{u} (Fin m)) :
      (freePolynomialCarrierLiftedBasis X ⊤ n).repr
        (H.val.app (op ⊤) (freePolynomialCarrierLiftedBasis X ⊤ m j)) i =
          freeSheafLinearMapMatrixEquiv X m n H i.down j.down := by
    have nativeEntry := congrFun
      (congrFun (freePolynomialCarrierLiftedBasis_matrix X m n H) i) j
    rw [LinearMap.toMatrix_apply] at nativeEntry
    exact nativeEntry
  letI : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  letI : DecidableEq (ULift.{u} (Fin n)) := Classical.decEq _
  have matrixEq :
      LinearMap.toMatrix (freePolynomialCarrierLiftedBasis X ⊤ m)
        (freePolynomialCarrierLiftedBasis X ⊤ n) ((H.val.app (op ⊤)).hom) =
          (fun (i : ULift.{u} (Fin n)) (j : ULift.{u} (Fin m)) =>
            freeSheafLinearMapMatrixEquiv X m n H i.down j.down) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact normalizedNativeEntry i j
  have h := affinePolynomialModuleMap_point (ι := ULift.{u} (Fin m)) (κ := ULift.{u} (Fin n)) H
    (RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X m).1.quasiCoherent
    (RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank X n).1.quasiCoherent
    ⟨⊤, isAffineOpen_top X⟩ (freePolynomialCarrierLiftedBasis X ⊤ m)
    (freePolynomialCarrierLiftedBasis X ⊤ n) S x
  change _ =
    (LinearMap.toMatrix (freePolynomialCarrierLiftedBasis X ⊤ m)
      (freePolynomialCarrierLiftedBasis X ⊤ n) ((H.val.app (op ⊤)).hom)).map
        (algebraMap (X.presheaf.obj (op ⊤)) S) *ᵥ _ at h
  rw [matrixEq] at h
  exact h

end SHIGURE.PolynomialRealizations
