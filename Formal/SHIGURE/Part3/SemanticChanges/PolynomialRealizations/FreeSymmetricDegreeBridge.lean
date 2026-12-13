import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSymmetricTensorBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Free symmetric powers and the actual homogeneous degree pieces

The inverse is constructed on monomials using unordered basis tensors.
No finiteness assumption on the basis index or division by factorials is used.

Implementation notes: the ambient symmetric algebra and its polynomial chart
are mathlib's existing objects. The readback is defined on the monomial basis
and projected to the fixed degree; its left inverse is proved on the tensor
basis. Averaging over permutations would require invertible factorials and
does not establish the required statement for arbitrary coefficient rings.
-/

universe u v w
noncomputable section
namespace SHIGURE.PolynomialRealizations

open scoped Classical

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {κ : Type w}

/-- The existing symmetric-algebra polynomial chart after the canonical tensor product. -/
def freeSymmetricChart (b : Module.Basis κ R M) (n : ℕ) :
    SymmetricDegree R M n →ₗ[R] MvPolynomial κ R :=
  (SymmetricAlgebra.equivMvPolynomial b).toLinearMap.comp (symPowerToAlgebra R M n)

/-- The chart API reduces a pure basis tensor to its monomial product. -/
@[simp] theorem freeSymmetricChart_basis_tprod (b : Module.Basis κ R M) (n : ℕ)
    (p : ULift.{u} (Fin n) → κ) :
    freeSymmetricChart b n (SymmetricPower.tprod R (fun i => b (p i))) =
      ∏ i, MvPolynomial.X (R := R) (p i) := by
  simp only [freeSymmetricChart, LinearMap.comp_apply, symPowerToAlgebra_tprod,
    AlgEquiv.toLinearMap_apply, map_prod, SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- A degree-n monomial is read back as the corresponding unordered basis tensor.
Other degrees are sent to zero, giving a linear map on the full polynomial algebra. -/
def freeSymmetricReadback (b : Module.Basis κ R M) (n : ℕ) :
    MvPolynomial κ R →ₗ[R] SymmetricDegree R M n :=
  (MvPolynomial.basisMonomials κ R).constr R fun d =>
    if h : d.sum (fun _ => id) = n then
      symBasisTensor b ((Sym.equivNatSum κ n).symm ⟨d, h⟩)
    else 0

/-- Monomial readback uses its unordered basis tensor exactly in degree n. -/
@[simp] theorem freeSymmetricReadback_monomial (b : Module.Basis κ R M) (n : ℕ)
    (d : κ →₀ ℕ) :
    freeSymmetricReadback b n (MvPolynomial.monomial d 1) =
      if h : d.sum (fun _ => id) = n then
        symBasisTensor b ((Sym.equivNatSum κ n).symm ⟨d, h⟩)
      else 0 :=
  (MvPolynomial.basisMonomials κ R).constr_basis R _ d

/-- With a chosen basis, check monomial reconstruction before passing to the symmetric quotient in
Proposition 7.9(3). -/
private theorem readback_chart_mk (b : Module.Basis κ R M) (n : ℕ) :
    (freeSymmetricReadback b n).comp
      ((freeSymmetricChart b n).comp
        (SymmetricPower.mk R (ULift.{u} (Fin n)) M)) =
      SymmetricPower.mk R (ULift.{u} (Fin n)) M := by
  apply (Basis.piTensorProduct (fun _ : ULift.{u} (Fin n) => b)).ext
  intro p
  simp only [Basis.piTensorProduct_apply, LinearMap.comp_apply]
  change freeSymmetricReadback b n
    (freeSymmetricChart b n (SymmetricPower.tprod R (fun i => b (p i)))) =
      SymmetricPower.tprod R (fun i => b (p i))
  rw [freeSymmetricChart_basis_tprod, ← monomial_basisTupleSym (R := R) p,
    freeSymmetricReadback_monomial, dif_pos (Sym.equivNatSum κ n (basisTupleSym p)).property]
  rw [Equiv.symm_apply_apply, symBasisTensor_basisTupleSym]

/-- Monomial reconstruction is a left inverse on the actual permutation quotient. -/
theorem freeSymmetricReadback_leftInverse (b : Module.Basis κ R M) (n : ℕ) :
    Function.LeftInverse (freeSymmetricReadback b n) (freeSymmetricChart b n) := by
  intro x
  induction x using AddCon.induction_on with
  | H t =>
    exact DFunLike.congr_fun (readback_chart_mk b n) t

/-- The canonical product map is injective over every commutative ring on a free module. -/
theorem symPowerToAlgebra_injective_of_basis (b : Module.Basis κ R M) (n : ℕ) :
    Function.Injective (symPowerToAlgebra R M n) := by
  intro x y h
  apply (freeSymmetricReadback_leftInverse b n).injective
  exact congrArg (SymmetricAlgebra.equivMvPolynomial b) h

/-- The quotient-lift basis tensor has its expected homogeneous monomial readout. -/
theorem freeSymmetricChart_symBasisTensor (b : Module.Basis κ R M) {n : ℕ}
    (s : Sym κ n) :
    freeSymmetricChart b n (symBasisTensor b s) =
      MvPolynomial.monomial (Sym.equivNatSum κ n s).val 1 := by
  obtain ⟨q, rfl⟩ := Sym.symEquivSym'.symm.surjective s
  induction q using Quotient.inductionOn with
  | h x =>
    change freeSymmetricChart b n (symBasisTensor b (Sym.ofVector x)) =
      MvPolynomial.monomial (Sym.equivNatSum κ n (Sym.ofVector x)).val 1
    let p : ULift.{u} (Fin n) → κ := fun i => x.get i.down
    have hp : basisTupleSym p = Sym.ofVector x := by
      unfold basisTupleSym
      change Sym.ofVector (List.Vector.ofFn x.get) = Sym.ofVector x
      rw [List.Vector.ofFn_get]
    rw [← hp, symBasisTensor_basisTupleSym, freeSymmetricChart_basis_tprod,
      monomial_basisTupleSym]

/-- Basis tensors have degree-n monomials as images, allowing the free chart in Proposition 7.9(3)
to land in the homogeneous piece. -/
private theorem freeSymmetricChart_mem (b : Module.Basis κ R M) (n : ℕ)
    (x : SymmetricDegree R M n) :
    freeSymmetricChart b n x ∈ MvPolynomial.homogeneousSubmodule κ R n := by
  let t := Basis.piTensorProduct (fun _ : ULift.{u} (Fin n) => b)
  have heq : (freeSymmetricChart b n).comp
      (SymmetricPower.mk R (ULift.{u} (Fin n)) M) =
      t.constr R (fun p => MvPolynomial.monomial
        (Sym.equivNatSum κ n (basisTupleSym p)).val 1) := by
    apply t.ext
    intro p
    simp only [LinearMap.comp_apply]
    rw [Module.Basis.constr_basis]
    rw [show t p = PiTensorProduct.tprod R (fun i => b (p i)) from
      Basis.piTensorProduct_apply (fun _ : ULift.{u} (Fin n) => b) p]
    change freeSymmetricChart b n
      (SymmetricPower.tprod R (fun i => b (p i))) = _
    rw [freeSymmetricChart_basis_tprod, monomial_basisTupleSym]
  have hle : LinearMap.range ((freeSymmetricChart b n).comp
      (SymmetricPower.mk R (ULift.{u} (Fin n)) M)) ≤
      MvPolynomial.homogeneousSubmodule κ R n := by
    rw [heq, Module.Basis.constr_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    apply MvPolynomial.isHomogeneous_monomial
    exact (Sym.equivNatSum κ n (basisTupleSym p)).property
  induction x using AddCon.induction_on with
  | H a => exact hle ⟨a, rfl⟩

/-- Homogeneity of degree n ensures monomial readback gives a right inverse to the chosen chart in
Proposition 7.9(3). -/
private theorem chart_readback_homogeneous (b : Module.Basis κ R M) (n : ℕ)
    (p : MvPolynomial κ R) (hp : p.IsHomogeneous n) :
    freeSymmetricChart b n (freeSymmetricReadback b n p) = p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp only [map_zero]
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | monomial d r hd =>
    have hd' : d.sum (fun _ => id) = n := by
      simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, id_eq] using hd
    have hsmul : MvPolynomial.monomial d r = r • MvPolynomial.monomial d (1 : R) := by
      simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, freeSymmetricReadback_monomial, dif_pos hd',
      freeSymmetricChart_symBasisTensor, Equiv.apply_symm_apply]

/-- The actual symmetric tensor quotient is exactly the homogeneous polynomial submodule. -/
def homogeneousSymPowerEquiv (b : Module.Basis κ R M) (n : ℕ) :
    SymmetricDegree R M n ≃ₗ[R] MvPolynomial.homogeneousSubmodule κ R n :=
  LinearEquiv.ofLinear
    ((freeSymmetricChart b n).codRestrict _ (freeSymmetricChart_mem b n))
    ((freeSymmetricReadback b n).comp (MvPolynomial.homogeneousSubmodule κ R n).subtype)
    (by
      apply LinearMap.ext
      intro p
      apply Subtype.ext
      exact chart_readback_homogeneous b n p.val p.property)
    (by
      apply LinearMap.ext
      intro x
      exact freeSymmetricReadback_leftInverse b n x)

/-- The homogeneous equivalence has the original symmetric-algebra chart as forward map. -/
@[simp] theorem homogeneousSymPowerEquiv_apply (b : Module.Basis κ R M) (n : ℕ)
    (x : SymmetricDegree R M n) :
    (homogeneousSymPowerEquiv b n x : MvPolynomial κ R) = freeSymmetricChart b n x := rfl

/-- The homogeneous equivalence retains the original canonical product for arbitrary factors. -/
@[simp] theorem homogeneousSymPowerEquiv_tprod (b : Module.Basis κ R M) (n : ℕ)
    (x : ULift.{u} (Fin n) → M) :
    (homogeneousSymPowerEquiv b n (SymmetricPower.tprod R x) : MvPolynomial κ R) =
      ∏ i, (SymmetricAlgebra.equivMvPolynomial b) (SymmetricAlgebra.ι R M (x i)) := by
  change (SymmetricAlgebra.equivMvPolynomial b)
    (symPowerToAlgebra R M n (SymmetricPower.tprod R x)) = _
  rw [symPowerToAlgebra_tprod, map_prod]

/-- Restricting the canonical product to its intrinsic image gives a linear equivalence. -/
def freeSymPowerDegreeEquiv (b : Module.Basis κ R M) (n : ℕ) :
    SymmetricDegree R M n ≃ₗ[R] intrinsicDegreePiece R M n :=
  LinearEquiv.ofBijective (symPowerToAlgebra R M n).rangeRestrict
    ⟨fun _ _ h => symPowerToAlgebra_injective_of_basis b n (congrArg Subtype.val h),
      (symPowerToAlgebra R M n).surjective_rangeRestrict⟩

/-- The equivalence to the intrinsic image preserves the canonical forward map. -/
@[simp] theorem freeSymPowerDegreeEquiv_apply (b : Module.Basis κ R M) (n : ℕ)
    (x : SymmetricDegree R M n) :
    (freeSymPowerDegreeEquiv b n x : SymmetricAlgebra R M) =
      symPowerToAlgebra R M n x := rfl

/-- The free monomial chart identifies the intrinsic degree piece with the actual homogeneous one. -/
theorem degreePiece_freeChart (b : Module.Basis κ R M) (n : ℕ) :
    Submodule.map (SymmetricAlgebra.equivMvPolynomial b).toLinearMap
        (intrinsicDegreePiece R M n) = MvPolynomial.homogeneousSubmodule κ R n := by
  apply le_antisymm
  · rintro _ ⟨p, ⟨x, rfl⟩, rfl⟩
    exact freeSymmetricChart_mem b n x
  · intro p hp
    refine ⟨symPowerToAlgebra R M n (freeSymmetricReadback b n p),
      ⟨freeSymmetricReadback b n p, rfl⟩, ?_⟩
    exact chart_readback_homogeneous b n p hp

end SHIGURE.PolynomialRealizations
