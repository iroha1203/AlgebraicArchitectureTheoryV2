import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricBoundedCoefficients
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedMonomialCoefficients

/-! # Intrinsic symmetric coefficients and independent all-algebra natural maps

Implementation notes: the semantic target is a subtype of the pre-existing
`NaturalMap`, tested at its generic input. Evaluation/extraction and their
whole-family inverses are inherited from the existing polynomial theorem.
The generator formulas use actual elements of the input dual and the actual
symmetric tensor quotient, rather than taking coefficient arrays as inputs.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open scoped Classical TensorProduct
open ConstrainedChanges.PolynomialNaturalMaps

variable (R : Type u) [CommRing R] (ι κ : Type u)

/-- Independent all-algebra natural maps whose extracted outputs have the original degree bound. -/
abbrev BoundedPolynomialNaturalMap (d : ℕ) :=
  {F : NaturalMap R ι κ // ∀ j, extract F j ∈ MvPolynomial.restrictTotalDegree ι R d}

/-- Restriction of the existing all-algebra correspondence to actual bounded polynomials. -/
def boundedPolynomialNaturalEquiv (d : ℕ) :
    (κ → MvPolynomial.restrictTotalDegree ι R d) ≃ BoundedPolynomialNaturalMap R ι κ d where
  toFun p := ⟨evaluate (fun j => (p j).val), by
    intro j
    rw [extract_evaluate]
    exact (p j).property⟩
  invFun F j := ⟨extract F.val j, F.property j⟩
  left_inv p := by
    funext j
    apply Subtype.ext
    exact congrFun (extract_evaluate (fun j => (p j).val)) j
  right_inv F := by
    apply Subtype.ext
    exact evaluate_extract F.val

/-- Evaluation keeps the existing semantic family on every coefficient algebra. -/
@[simp] theorem boundedPolynomialNaturalEquiv_app (d : ℕ)
    (p : κ → MvPolynomial.restrictTotalDegree ι R d)
    (S : Type u) [CommRing S] [Algebra R S] (x : ι → S) (j : κ) :
    (boundedPolynomialNaturalEquiv R ι κ d p).val.app S x j =
      MvPolynomial.aeval x (p j).val := rfl

variable [Finite ι] [Finite κ]

/-- The intrinsic symmetric coefficient module classifies independently supplied bounded natural maps. -/
def symmetricCoefficientNaturalEquiv (d : ℕ) :
    SymmetricCoefficientModule R (ι → R) (κ → R) d ≃
      BoundedPolynomialNaturalMap R ι κ d :=
  (symmetricCoefficientPolynomialEquiv R ι κ d).toEquiv.trans
    (boundedPolynomialNaturalEquiv R ι κ d)

/-- Generic extraction of the constructed family is its actual free polynomial readout. -/
@[simp] theorem symmetricCoefficientNaturalEquiv_extract (d : ℕ)
    (c : SymmetricCoefficientModule R (ι → R) (κ → R) d) (j : κ) :
    extract (symmetricCoefficientNaturalEquiv R ι κ d c).val j =
      (symmetricCoefficientPolynomialEquiv R ι κ d c j).val :=
  congrFun (extract_evaluate _) j

/-- Every all-algebra output evaluates the original polynomial readout. -/
@[simp] theorem symmetricCoefficientNaturalEquiv_app (d : ℕ)
    (c : SymmetricCoefficientModule R (ι → R) (κ → R) d)
    (S : Type u) [CommRing S] [Algebra R S] (x : ι → S) (j : κ) :
    (symmetricCoefficientNaturalEquiv R ι κ d c).val.app S x j =
      MvPolynomial.aeval x (symmetricCoefficientPolynomialEquiv R ι κ d c j).val := rfl

/-- Reconstruction and extraction recover the entire intrinsic tensor coefficient. -/
theorem symmetricCoefficientNaturalEquiv_symm_apply_apply (d : ℕ)
    (c : SymmetricCoefficientModule R (ι → R) (κ → R) d) :
    (symmetricCoefficientNaturalEquiv R ι κ d).symm
      (symmetricCoefficientNaturalEquiv R ι κ d c) = c :=
  (symmetricCoefficientNaturalEquiv R ι κ d).symm_apply_apply c

/-- Every independent bounded semantic family is recovered on all algebras, with its bound. -/
theorem symmetricCoefficientNaturalEquiv_apply_symm_apply (d : ℕ)
    (F : BoundedPolynomialNaturalMap R ι κ d) :
    symmetricCoefficientNaturalEquiv R ι κ d
      ((symmetricCoefficientNaturalEquiv R ι κ d).symm F) = F :=
  (symmetricCoefficientNaturalEquiv R ι κ d).apply_symm_apply F

/-- The existing bounded-array readout extracts the same generic coefficient of the semantic family. -/
theorem symmetricCoefficientNaturalEquiv_bounded_readout (d : ℕ)
    (c : SymmetricCoefficientModule R (ι → R) (κ → R) d)
    (j : κ) (ν : BoundedMonomial ι d) :
    (boundedPolynomialEquiv R ι d).symm
      (symmetricCoefficientPolynomialEquiv R ι κ d c j) ν =
      MvPolynomial.coeff ν.val (extract (symmetricCoefficientNaturalEquiv R ι κ d c).val j) := by
  rw [boundedPolynomialEquiv_symm_apply, symmetricCoefficientNaturalEquiv_extract]

/-- The linear polynomial representing an actual functional on the original input module. -/
def freeDualPolynomial (f : Module.Dual R (ι → R)) : MvPolynomial ι R :=
  SymmetricAlgebra.equivMvPolynomial (finiteFreeDualBasis R ι)
    (SymmetricAlgebra.ι R (Module.Dual R (ι → R)) f)

/-- On the original coefficient ring, the linear polynomial evaluates to the actual dual action. -/
theorem freeDualPolynomial_aeval (f : Module.Dual R (ι → R)) (x : ι → R) :
    MvPolynomial.aeval x (freeDualPolynomial R ι f) = f x := by
  let L : Module.Dual R (ι → R) →ₗ[R] R :=
    (MvPolynomial.aeval x).toLinearMap.comp
      ((SymmetricAlgebra.equivMvPolynomial (finiteFreeDualBasis R ι)).toLinearMap.comp
        (SymmetricAlgebra.ι R (Module.Dual R (ι → R))))
  have h : L = Module.Dual.eval R (ι → R) x := by
    apply (finiteFreeDualBasis R ι).ext
    intro i
    change MvPolynomial.aeval x
      (SymmetricAlgebra.equivMvPolynomial (finiteFreeDualBasis R ι)
        (SymmetricAlgebra.ι R _ (finiteFreeDualBasis R ι i))) =
      finiteFreeDualBasis R ι i x
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X,
      finiteFreeDualBasis_apply]
  exact DFunLike.congr_fun h f

/-- The polynomial of the actual coordinate functional retains its original variable. -/
@[simp] theorem freeDualPolynomial_basis (i : ι) :
    freeDualPolynomial R ι (finiteFreeDualBasis R ι i) = MvPolynomial.X i :=
  SymmetricAlgebra.equivMvPolynomial_ι_apply _ i

/-- Scalar extension evaluates each original dual functional by its values on the input basis. -/
theorem freeDualPolynomial_aeval_sum [Fintype ι]
    (f : Module.Dual R (ι → R))
    (S : Type u) [CommRing S] [Algebra R S] (x : ι → S) :
    MvPolynomial.aeval x (freeDualPolynomial R ι f) =
      ∑ i, algebraMap R S (f (Pi.basisFun R ι i)) * x i := by
  let L : Module.Dual R (ι → R) →ₗ[R] S :=
    (MvPolynomial.aeval x).toLinearMap.comp
      ((SymmetricAlgebra.equivMvPolynomial (finiteFreeDualBasis R ι)).toLinearMap.comp
        (SymmetricAlgebra.ι R (Module.Dual R (ι → R))))
  change L f = _
  calc
    L f = L (∑ i, (finiteFreeDualBasis R ι).repr f i • finiteFreeDualBasis R ι i) :=
      congrArg L ((finiteFreeDualBasis R ι).sum_repr f).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change (finiteFreeDualBasis R ι).repr f i •
        MvPolynomial.aeval x (freeDualPolynomial R ι (finiteFreeDualBasis R ι i)) = _
      rw [freeDualPolynomial_basis, MvPolynomial.aeval_X]
      change (Pi.basisFun R ι).dualBasis.repr f i • x i = _
      rw [Module.Basis.dualBasis_repr, Algebra.smul_def]

/-- An output vector and an actual pure dual tensor in one of the bounded degrees. -/
def boundedSymmetricGenerator (d : ℕ) (n : Fin (d + 1)) (y : κ → R)
    (f : ULift.{u} (Fin n.val) → Module.Dual R (ι → R)) :
    SymmetricCoefficientModule R (ι → R) (κ → R) d :=
  y ⊗ₜ[R] DirectSum.lof R (Fin (d + 1))
    (fun i => SymmetricDegree R (Module.Dual R (ι → R)) i.val) n
      (SymmetricPower.tprod R f)

/-- The canonical tensor generator reads as a product of its actual dual linear forms. -/
theorem symmetricCoefficientPolynomialEquiv_generator (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (f : ULift.{u} (Fin n.val) → Module.Dual R (ι → R)) (j : κ) :
    (symmetricCoefficientPolynomialEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y f) j : MvPolynomial ι R) =
      MvPolynomial.C (y j) * ∏ a, freeDualPolynomial R ι (f a) := by
  rw [boundedSymmetricGenerator, symmetricCoefficientPolynomialEquiv_tmul]
  change y j • (boundedSymmetricDualPolynomialEquiv R ι d
    (DirectSum.lof R _ _ n (SymmetricPower.tprod R f)) : MvPolynomial ι R) = _
  rw [boundedSymmetricDualPolynomialEquiv_lof, homogeneousSymPowerEquiv_tprod,
    MvPolynomial.smul_eq_C_mul]
  rfl

/-- A pure dual basis tensor has its original monomial, including constants and empty types. -/
theorem symmetricCoefficientPolynomialEquiv_basis_generator (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (p : ULift.{u} (Fin n.val) → ι) (j : κ) :
    (symmetricCoefficientPolynomialEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y (fun a => finiteFreeDualBasis R ι (p a))) j :
      MvPolynomial ι R) = MvPolynomial.C (y j) * ∏ a, MvPolynomial.X (p a) := by
  rw [symmetricCoefficientPolynomialEquiv_generator]
  simp only [freeDualPolynomial_basis]

/-- Repeated coordinate functionals give the original coordinate power, including the square gate. -/
theorem symmetricCoefficientPolynomialEquiv_coordinate_power (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (a : ι) (j : κ) :
    (symmetricCoefficientPolynomialEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y (fun _ => finiteFreeDualBasis R ι a)) j :
      MvPolynomial ι R) = MvPolynomial.C (y j) * MvPolynomial.X a ^ n.val := by
  rw [symmetricCoefficientPolynomialEquiv_basis_generator]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]

/-- Generic extraction reads every original monomial coefficient of the intrinsic generator. -/
theorem symmetricCoefficientNaturalEquiv_generator_coeff (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (f : ULift.{u} (Fin n.val) → Module.Dual R (ι → R))
    (j : κ) (ν : ι →₀ ℕ) :
    MvPolynomial.coeff ν (extract (symmetricCoefficientNaturalEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y f)).val j) =
      y j * MvPolynomial.coeff ν (∏ a, freeDualPolynomial R ι (f a)) := by
  rw [symmetricCoefficientNaturalEquiv_extract, symmetricCoefficientPolynomialEquiv_generator,
    MvPolynomial.coeff_C_mul]

/-- All coefficient algebras evaluate the canonical generator by the same dual linear forms. -/
theorem symmetricCoefficientNaturalEquiv_generator (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (f : ULift.{u} (Fin n.val) → Module.Dual R (ι → R))
    (S : Type u) [CommRing S] [Algebra R S] (x : ι → S) (j : κ) :
    (symmetricCoefficientNaturalEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y f)).val.app S x j =
      algebraMap R S (y j) * ∏ a, MvPolynomial.aeval x (freeDualPolynomial R ι (f a)) := by
  rw [symmetricCoefficientNaturalEquiv_app, symmetricCoefficientPolynomialEquiv_generator]
  simp only [map_mul, map_prod, MvPolynomial.aeval_C]

/-- On every algebra, the generator is a product of the scalar-extended original dual evaluations. -/
theorem symmetricCoefficientNaturalEquiv_generator_linear_forms [Fintype ι]
    (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (f : ULift.{u} (Fin n.val) → Module.Dual R (ι → R))
    (S : Type u) [CommRing S] [Algebra R S] (x : ι → S) (j : κ) :
    (symmetricCoefficientNaturalEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y f)).val.app S x j =
      algebraMap R S (y j) *
        ∏ a, ∑ i, algebraMap R S (f a (Pi.basisFun R ι i)) * x i := by
  rw [symmetricCoefficientNaturalEquiv_generator]
  simp_rw [freeDualPolynomial_aeval_sum]

/-- On the original ring, the generator is precisely the product of actual dual evaluations. -/
theorem symmetricCoefficientNaturalEquiv_generator_self (d : ℕ) (n : Fin (d + 1))
    (y : κ → R) (f : ULift.{u} (Fin n.val) → Module.Dual R (ι → R))
    (x : ι → R) (j : κ) :
    (symmetricCoefficientNaturalEquiv R ι κ d
      (boundedSymmetricGenerator R ι κ d n y f)).val.app R x j =
      y j * ∏ a, f a x := by
  rw [symmetricCoefficientNaturalEquiv_generator]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, freeDualPolynomial_aeval]

end SHIGURE.PolynomialRealizations
