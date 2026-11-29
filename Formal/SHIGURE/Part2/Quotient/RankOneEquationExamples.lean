import Formal.SHIGURE.Part2.Quotient.BasedRealizationGeometry
import Formal.SHIGURE.Part2.Quotient.GenericQuotientActions
import Formal.SHIGURE.Part2.Families.AffineSchemeComparison
import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Polynomial.Basic

/-! # Rank-one square-zero operators

Example 6.8 retains the written unary equation N² = 0, its explicit
coefficient scheme and its genuine dual-number families.

## Implementation notes
The unary operation uses the actual tensor right unitor. Polynomial Law
semantics retain every scalar extension, including nonreduced rings.
The native coefficient scheme is compared through its unique marked basis
chart and original residual quotient. Universal unary coefficients construct
the inverse algebra maps. Commutation of actual free-line sheaf endomorphisms
then proves the native rank-one conjugation action is trivial.
-/

namespace SHIGURE.RealizationFamilies.Quotient.Examples
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent TensorRealization
open scoped TensorProduct MonoidalCategory
noncomputable section
universe u

/-- One sort and a single unary primitive N, with all other families empty. -/
def squareZeroSignature : Signature.{u} where
  SortType := PUnit.{u+1}
  Total := PUnit.{u+1}
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity _ := ⟨[PUnit.unit], PUnit.unit⟩
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- Apply the single unary symbol to one written polynomial term. -/
def unaryTerm (k : Type u) (t : PolynomialTerm k squareZeroSignature.{u} [PUnit.unit] PUnit.unit) :
    PolynomialTerm k squareZeroSignature.{u} [PUnit.unit] PUnit.unit :=
  .total PUnit.unit (fun i => by cases i with | mk s v => cases s; exact t)

/-- The one written unary Law is N² = 0, not the stronger equation N = 0. -/
def squareZeroLaws (k : Type u) [CommRing k] : AffineLawPresentation k squareZeroSignature.{u} where
  tensorIndex := PEmpty
  tensorLaw := PEmpty.elim
  polynomialIndex := PUnit
  inputs _ := [PUnit.unit]
  output _ := PUnit.unit
  polynomialLaw _ := {
    left := unaryTerm k (unaryTerm k (.var .here))
    right := @PolynomialTerm.zero k squareZeroSignature.{u} [PUnit.unit] PUnit.unit }

/-- The unary primitive interpreted as an endomorphism of the actual
carrier sheaf, through the one-input tensor comparison. -/
def unaryEndomorphism {T : Scheme.{u}}
    (A : SchemeTensorStructure T squareZeroSignature.{u}) :
    A.carrier PUnit.unit ⟶ A.carrier PUnit.unit := by
  let M := A.carrier PUnit.unit
  letI : MonoidalCategory T.PresheafOfModules :=
    PresheafOfModules.monoidalCategory (R := T.presheaf)
  let e : tensorModule M (unitModule T) ≅ M :=
    (PresheafOfModules.sheafification (𝟙 T.ringCatSheaf.val)).mapIso
      (MonoidalCategory.rightUnitor M.val) ≪≫
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 T.ringCatSheaf.val)).counit).app M
  exact e.inv ≫ A.total PUnit.unit

/-- The unary primitive as an ordinary coefficient-linear operator. -/
def unaryLinear {R : Type u} [CommRing R] (A : TensorStructure R squareZeroSignature.{u}) :
    A.carrier PUnit.unit →ₗ[R] A.carrier PUnit.unit :=
  (PiTensorProduct.lift (A.total PUnit.unit)).comp
    (singleArgumentEquiv A.carrier PUnit.unit).symm.toLinearMap

/-- A unary multilinear operation is its single-input linear operator. -/
theorem unaryLinear_apply {R : Type u} [CommRing R]
    (A : TensorStructure R squareZeroSignature.{u})
    (x : ∀ i : TensorPosition [PUnit.unit], A.carrier i.1) :
    unaryLinear A (x ⟨PUnit.unit, .here⟩) = A.total PUnit.unit x := by
  have h := singleArgumentEquiv_tprod A.carrier PUnit.unit x
  dsimp only [unaryLinear, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← h]
  change PiTensorProduct.lift (A.total PUnit.unit)
    ((singleArgumentEquiv A.carrier PUnit.unit).symm
      ((singleArgumentEquiv A.carrier PUnit.unit) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact PiTensorProduct.lift.tprod _

/-- Written unary application evaluates through the coefficient-linear operator. -/
theorem unaryTerm_eval {k R : Type u} [CommRing k] [CommRing R]
    (c : k →+* R) (A : TensorStructure R squareZeroSignature.{u})
    (x : ∀ i : TensorPosition [PUnit.unit], A.carrier i.1)
    (t : PolynomialTerm k squareZeroSignature.{u} [PUnit.unit] PUnit.unit) :
    (unaryTerm k t).eval c A x = unaryLinear A (t.eval c A x) := by
  change A.total PUnit.unit _ = _
  rw [← unaryLinear_apply]

/-- The linear unary operator commutes with the actual extension of coefficients. -/
theorem unaryLinear_extend {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (A : TensorStructure R squareZeroSignature.{u}) :
    unaryLinear (extendStructure R S A) = (unaryLinear A).baseChange S := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r m =>
    have unit : unaryLinear (extendStructure R S A) ((1 : S) ⊗ₜ[R] m) =
        (1 : S) ⊗ₜ[R] unaryLinear A m := by
      rw [unaryLinear_apply (extendStructure R S A) (fun _ => (1 : S) ⊗ₜ[R] m)]
      change extendOperation R A.carrier S (A.total PUnit.unit)
        (fun _ => (1 : S) ⊗ₜ[R] m) = _
      rw [extendOperation_unit]
      rw [unaryLinear_apply A (fun _ => m)]
      rfl
    have scalar : r ⊗ₜ[R] m = r • ((1 : S) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [scalar, map_smul, unit, map_smul]
    rfl

/-- The universal polynomial test for N² = 0 is exactly the square of
its coefficient-linear unary operator, without a freeness assumption. -/
theorem squareZero_polynomialLaw_iff {k R : Type u} [CommRing k] [CommRing R]
    (c : k →+* R) (A : TensorStructure R squareZeroSignature.{u}) :
    ((squareZeroLaws k).polynomialLaw PUnit.unit).Holds c A ↔
      (unaryLinear A).comp (unaryLinear A) = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro m
    have value := h R (fun _ => (1 : R) ⊗ₜ[R] m)
    change (unaryTerm k (unaryTerm k (.var .here))).eval _ _ _ = 0 at value
    rw [unaryTerm_eval, unaryTerm_eval] at value
    change unaryLinear (extendStructure R R A)
      (unaryLinear (extendStructure R R A) ((1 : R) ⊗ₜ[R] m)) = 0 at value
    rw [unaryLinear_extend] at value
    change (1 : R) ⊗ₜ[R] (unaryLinear A (unaryLinear A m)) = 0 at value
    have native := congrArg (TensorProduct.lid R (A.carrier PUnit.unit)) value
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using native
  · intro h S _ _ x
    change (unaryTerm k (unaryTerm k (.var .here))).eval _ _ _ = 0
    rw [unaryTerm_eval, unaryTerm_eval]
    change unaryLinear (extendStructure R S A)
      (unaryLinear (extendStructure R S A) (x ⟨PUnit.unit, .here⟩)) = 0
    rw [unaryLinear_extend]
    have square : ((unaryLinear A).baseChange S).comp ((unaryLinear A).baseChange S) = 0 := by
      rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_zero]
    exact LinearMap.congr_fun square _

/-- The original tensor right-unitor used by the fixed unary definition
is the general coherence API's right unitor. -/
theorem unaryEndomorphism_eq {T : Scheme.{u}}
    (A : SchemeTensorStructure T squareZeroSignature.{u}) :
    unaryEndomorphism A = (tensorModuleRightUnit (A.carrier PUnit.unit)).inv ≫
      A.total PUnit.unit := by
  have h : (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 T.ringCatSheaf.val)).counit).app (A.carrier PUnit.unit) =
      moduleSheafificationIso (A.carrier PUnit.unit) := by
    apply Iso.ext
    rfl
  dsimp only [unaryEndomorphism]
  rw [h]
  rfl

/-- The inverse right unitor sends each section to its pure tensor with 1. -/
private theorem rightUnit_inv_section {T : Scheme.{u}} (M : T.Modules)
    (U : T.Opens) (m : M.val.obj (op U)) :
    (tensorModuleRightUnit M).inv.val.app (op U) m =
      tensorModulePure M (unitModule T) (op U) m (1 : Γ(T, U)) := by
  have pure := tensorModuleRightUnit_pure M (op U) m (1 : Γ(T, U))
  rw [one_smul] at pure
  calc
    _ = (tensorModuleRightUnit M).inv.val.app (op U)
        ((tensorModuleRightUnit M).hom.val.app (op U)
          (tensorModulePure M (unitModule T) (op U) m (1 : Γ(T, U)))) :=
      congrArg ((tensorModuleRightUnit M).inv.val.app (op U)) pure.symm
    _ = _ := congrArg (fun f => f.val.app (op U)
    (tensorModulePure M (unitModule T) (op U) m (1 : Γ(T, U))))
      (tensorModuleRightUnit M).hom_inv_id

/-- The sheaf unary operator acts on sections by the same unary linear
operation used by the original written polynomial semantics. -/
theorem unaryEndomorphism_sections {T : Scheme.{u}}
    (A : SchemeTensorStructure T squareZeroSignature.{u}) (U : T.Opens)
    (m : (A.carrier PUnit.unit).val.obj (op U)) :
    (unaryEndomorphism A).val.app (op U) m =
      unaryLinear (sectionsStructure A U) m := by
  rw [unaryEndomorphism_eq]
  change (A.total PUnit.unit).val.app (op U)
    ((tensorModuleRightUnit (A.carrier PUnit.unit)).inv.val.app (op U) m) = _
  rw [rightUnit_inv_section, unaryLinear_apply (sectionsStructure A U) (fun _ => m)]
  change _ = (A.total PUnit.unit).val.app (op U)
    (pureTensorSections A.carrier U [PUnit.unit] (fun _ => m))
  rw [pureTensorSections_cons, pureTensorSections_nil]
  rfl

/-- The written scheme Law has exactly the square-zero interpretation. -/
theorem squareZeroLaws_iff (k : Type u) [CommRing k] {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (A : SchemeTensorStructure T squareZeroSignature.{u}) :
    SatisfiesSchemeLaws (squareZeroLaws k) b A ↔
      unaryEndomorphism A ≫ unaryEndomorphism A = 0 := by
  constructor
  · intro h
    apply (SheafOfModules.toSheaf T.ringCatSheaf).map_injective
    apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext (A.carrier PUnit.unit).presheaf
      ((SheafOfModules.toSheaf T.ringCatSheaf).obj (A.carrier PUnit.unit))
      (show TopologicalSpace.Opens.IsBasis (Set.range (fun U : T.affineOpens => U.1)) by
        simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using T.isBasis_affineOpens)
    intro U
    ext m
    change (unaryEndomorphism A).val.app (op U.1)
      ((unaryEndomorphism A).val.app (op U.1) m) = 0
    rw [unaryEndomorphism_sections, unaryEndomorphism_sections]
    exact LinearMap.congr_fun ((squareZero_polynomialLaw_iff (sectionBaseMap b U.1)
      (sectionsStructure A U.1)).mp (h.polynomial U PUnit.unit)) m
  · intro h U
    constructor
    · intro i
      exact nomatch i
    · intro i
      cases i
      apply (squareZero_polynomialLaw_iff (sectionBaseMap b U.1) (sectionsStructure A U.1)).mpr
      apply LinearMap.ext
      intro m
      have square := congrArg (fun f => f.val.app (op U.1) m) h
      change (unaryEndomorphism A).val.app (op U.1)
        ((unaryEndomorphism A).val.app (op U.1) m) = 0 at square
      rw [unaryEndomorphism_sections, unaryEndomorphism_sections] at square
      exact square


/-- The explicit rank-one coefficient scheme with nilpotent parameter. -/
def squareZeroScheme (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))))

/-- The quotient coefficient ring carries its actual map from k. -/
def squareZeroSchemeBase (k : Type u) [CommRing k] :
    squareZeroScheme k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k _))

/-- Conjugation of a rank-one scalar is trivial, including nilpotent scalars. -/
def squareZeroAction (k : Type u) [CommRing k] :
    RightSchemeAction (generalLinearScheme (CommRingCat.of k) 1)
      (Over.mk (squareZeroSchemeBase k)) :=
  trivialAction _ _

/-- The coefficient hom for the genuine dual-number family N = a ε. -/
def squareZeroDualHom (k : Type u) [CommRing k] (a : k) :
    (Polynomial k ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))) →ₐ[k] DualNumber k := by
  refine Ideal.Quotient.liftₐ _ (Polynomial.aeval (a • DualNumber.eps)) ?_
  change Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k)) ≤
    RingHom.ker (Polynomial.aeval (a • DualNumber.eps)).toRingHom
  apply Ideal.span_le.mpr
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  change (Polynomial.aeval (a • DualNumber.eps)) (Polynomial.X ^ 2) = 0
  rw [map_pow, Polynomial.aeval_X]
  rw [pow_two, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

/-- The parameter is sent to a ε, so the family retains infinitesimal
operators that would disappear if N² = 0 were replaced by N = 0. -/
theorem squareZeroDualHom_parameter (k : Type u) [CommRing k] (a : k) :
    squareZeroDualHom k a (Ideal.Quotient.mk _ Polynomial.X) = a • DualNumber.eps := by
  exact Polynomial.aeval_X _


/-- Multiplication by the actual dual-number scalar a ε on its free line. -/
def dualNumberOperator (k : Type u) [CommRing k] (a : k) :
    ModuleCat.of (DualNumber k) (DualNumber k) ⟶ ModuleCat.of (DualNumber k) (DualNumber k) :=
  ModuleCat.ofHom (LinearMap.mul (DualNumber k) (DualNumber k) (a • DualNumber.eps))

/-- The operator's coefficient is the requested infinitesimal scalar. -/
theorem dualNumberOperator_apply (k : Type u) [CommRing k] (a : k) (x : DualNumber k) :
    dualNumberOperator k a x = (a • DualNumber.eps) * x := rfl

/-- The actual dual-number multiplication operator is square zero. -/
theorem dualNumberOperator_square (k : Type u) [CommRing k] (a : k) :
    dualNumberOperator k a ≫ dualNumberOperator k a = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (a • DualNumber.eps) * ((a • DualNumber.eps) * x) = 0
  rw [← mul_assoc, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero, zero_mul]

/-- The sheaf structure of Example 6.8 uses its actual rank-one associated
module and multiplication by a ε after the unary tensor unitor. -/
def squareZeroDualStructure (k : Type u) [CommRing k] (a : k) :
    SchemeTensorStructure (Spec (CommRingCat.of (DualNumber k))) squareZeroSignature.{u} where
  carrier _ := (tilde.functor (CommRingCat.of (DualNumber k))).obj
    (ModuleCat.of (DualNumber k) (DualNumber k))
  total _ := (tensorModuleRightUnit _).hom ≫
    (tilde.functor (CommRingCat.of (DualNumber k))).map (dualNumberOperator k a)
  quantity q := nomatch q

/-- The actual sheaf unary operation of the dual-number structure is the
associated sheaf of multiplication by a ε. -/
theorem squareZeroDualStructure_operator (k : Type u) [CommRing k] (a : k) :
    unaryEndomorphism (squareZeroDualStructure k a) =
      (tilde.functor (CommRingCat.of (DualNumber k))).map (dualNumberOperator k a) := by
  rw [unaryEndomorphism_eq]
  change (tensorModuleRightUnit _).inv ≫ ((tensorModuleRightUnit _).hom ≫ _) = _
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The dual-number realization in Example 6.8 is an actual sheaf
realization over Spec(k[ε]), with the prescribed finite locally free rank. -/
def squareZeroDualRealization (k : Type u) [CommRing k] (a : k) :
    SchemeRealization (squareZeroLaws k) (fun _ => 1)
      (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) := by
  refine ⟨squareZeroDualStructure k a, ?_, ?_⟩
  · intro s
    change IsFiniteLocallyFreeOfRank
      ((tilde.functor (CommRingCat.of (DualNumber k))).obj
        (ModuleCat.of (DualNumber k) (DualNumber k))) 1
    apply (affineTilde_finiteLocallyFreeOfRank_iff (R := CommRingCat.of (DualNumber k))
      (ModuleCat.of (DualNumber k) (DualNumber k)) 1).mpr
    refine ⟨CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
      ⟨inferInstance, inferInstance⟩, ?_⟩
    intro p
    letI := p.nontrivial
    exact congrFun (Module.rankAtStalk_self (R := DualNumber k)) p
  · apply (squareZeroLaws_iff k _ _).mpr
    rw [squareZeroDualStructure_operator, ← Functor.map_comp, dualNumberOperator_square]
    exact tilde.map_zero

/-- Its actual carrier sheaf is the standard rank-one associated module. -/
def squareZeroDualCarrierIso (k : Type u) [CommRing k] (a : k) :
    ((squareZeroDualRealization k a).obj.carrier PUnit.unit) ≅
      (tilde.functor (CommRingCat.of (DualNumber k))).obj
        (ModuleCat.of (DualNumber k) (DualNumber k)) := Iso.refl _

/-- The dual-number realization has exactly N = a ε on its actual
carrier sheaf, through the associated-module comparison above. -/
theorem squareZeroDualRealization_operator (k : Type u) [CommRing k] (a : k) :
    unaryEndomorphism (squareZeroDualRealization k a).obj ≫ (squareZeroDualCarrierIso k a).hom =
      (squareZeroDualCarrierIso k a).hom ≫
        (tilde.functor (CommRingCat.of (DualNumber k))).map (dualNumberOperator k a) := by
  change unaryEndomorphism (squareZeroDualStructure k a) ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id, Category.id_comp, squareZeroDualStructure_operator]

/-- Distinct coefficients give distinct actual dual-number linear operators. -/
theorem dualNumberOperator_eq_iff (k : Type u) [CommRing k] (a b : k) :
    dualNumberOperator k a = dualNumberOperator k b ↔ a = b := by
  constructor
  · intro h
    have value := ConcreteCategory.congr_hom h (1 : DualNumber k)
    change (a • (DualNumber.eps : DualNumber k)) * (1 : DualNumber k) =
      (b • (DualNumber.eps : DualNumber k)) * (1 : DualNumber k) at value
    have coefficient := congrArg TrivSqZeroExt.snd value
    simpa only [dualNumberOperator_apply, mul_one, TrivSqZeroExt.snd_smul,
      DualNumber.snd_eps, smul_eq_mul, mul_one] using coefficient
  · intro h
    subst b
    rfl

/-- A nonzero infinitesimal coefficient gives a nonzero operator. -/
theorem dualNumberOperator_ne_zero (k : Type u) [CommRing k] (a : k) (ha : a ≠ 0) :
    dualNumberOperator k a ≠ 0 := by
  intro h
  have value := ConcreteCategory.congr_hom h (1 : DualNumber k)
  change (a • (DualNumber.eps : DualNumber k)) * (1 : DualNumber k) = (0 : DualNumber k) at value
  have coefficient := congrArg TrivSqZeroExt.snd value
  exact ha (by simpa only [dualNumberOperator_apply, mul_one, TrivSqZeroExt.snd_smul,
    DualNumber.snd_eps, smul_eq_mul, mul_one, TrivSqZeroExt.snd_zero]
    using coefficient)

/-- The prescribed actual sheaf operators retain all dual-number coefficients. -/
theorem squareZeroDualStructure_operator_eq_iff (k : Type u) [CommRing k] (a b : k) :
    unaryEndomorphism (squareZeroDualStructure k a) =
      unaryEndomorphism (squareZeroDualStructure k b) ↔ a = b := by
  rw [squareZeroDualStructure_operator, squareZeroDualStructure_operator]
  letI := (tilde.fullyFaithfulFunctor (R := CommRingCat.of (DualNumber k))).faithful
  exact ⟨fun h => (dualNumberOperator_eq_iff k a b).mp
    ((tilde.functor (CommRingCat.of (DualNumber k))).map_injective h),
    fun h => by subst b; rfl⟩

/-- Nonzero infinitesimal coefficients survive as nonzero actual sheaf
endomorphisms in the Example 6.8 realization. -/
theorem squareZeroDualRealization_operator_ne_zero (k : Type u) [CommRing k]
    (a : k) (ha : a ≠ 0) :
    unaryEndomorphism (squareZeroDualRealization k a).obj ≠ 0 := by
  change unaryEndomorphism (squareZeroDualStructure k a) ≠ 0
  rw [squareZeroDualStructure_operator]
  intro h
  letI := (tilde.fullyFaithfulFunctor (R := CommRingCat.of (DualNumber k))).faithful
  apply dualNumberOperator_ne_zero k a ha
  apply (tilde.functor (CommRingCat.of (DualNumber k))).map_injective
  exact h.trans tilde.map_zero.symm

/-- Reduction modulo ε sends every infinitesimal coefficient back to zero,
which is the claimed lift of the zero rank-one operator in Example 6.8. -/
theorem squareZeroDualHom_reduction_parameter (k : Type u) [CommRing k] (a : k) :
    (TrivSqZeroExt.fstHom k k k).comp (squareZeroDualHom k a)
      (Ideal.Quotient.mk _ Polynomial.X) = 0 := by
  change TrivSqZeroExt.fst (squareZeroDualHom k a (Ideal.Quotient.mk _ Polynomial.X)) = 0
  rw [squareZeroDualHom_parameter, TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero]

/-- The same unary signature with identity operator on the actual free line
supplies the negative written-Law instance. -/
def identityUnaryStructure (k : Type u) [CommRing k] :
    SchemeTensorStructure (Spec (CommRingCat.of k)) squareZeroSignature.{u} where
  carrier _ := (tilde.functor (CommRingCat.of k)).obj (ModuleCat.of k k)
  total _ := (tensorModuleRightUnit _).hom
  quantity q := nomatch q

/-- The identity fixture's actual unary operator is the identity sheaf map. -/
theorem identityUnaryStructure_operator (k : Type u) [CommRing k] :
    unaryEndomorphism (identityUnaryStructure k) = 𝟙 _ := by
  rw [unaryEndomorphism_eq]
  exact (tensorModuleRightUnit _).inv_hom_id

/-- The identity fixture has the same finite locally free rank as Example 6.8. -/
theorem identityUnaryStructure_rank (k : Type u) [CommRing k]
    (s : squareZeroSignature.SortType) :
    IsFiniteLocallyFreeOfRank ((identityUnaryStructure k).carrier s) 1 := by
  apply (affineTilde_finiteLocallyFreeOfRank_iff (R := CommRingCat.of k)
    (ModuleCat.of k k) 1).mpr
  refine ⟨CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨inferInstance, inferInstance⟩, ?_⟩
  intro p
  letI := p.nontrivial
  exact congrFun (Module.rankAtStalk_self (R := k)) p

/-- Over a nonzero coefficient ring the identity free-line operator fails
N² = 0, while the dual-number family above satisfies that same written Law. -/
theorem identityUnaryStructure_not_satisfies (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ SatisfiesSchemeLaws (squareZeroLaws k) (𝟙 _) (identityUnaryStructure k) := by
  intro h
  have square := (squareZeroLaws_iff k (𝟙 _) (identityUnaryStructure k)).mp h
  rw [identityUnaryStructure_operator, Category.id_comp] at square
  have coefficient : (𝟙 (ModuleCat.of k k)) = 0 := by
    letI := (tilde.fullyFaithfulFunctor (R := CommRingCat.of k)).faithful
    apply (tilde.functor (CommRingCat.of k)).map_injective
    calc
      _ = 𝟙 _ := (tilde.functor (CommRingCat.of k)).map_id _
      _ = 0 := square
      _ = _ := tilde.map_zero.symm
  exact one_ne_zero (ConcreteCategory.congr_hom coefficient (1 : k))

/-- The unary example's actual sort family is finite. -/
instance : Finite squareZeroSignature.{u}.SortType := by
  change Finite PUnit.{u + 1}
  infer_instance

/-- The only equal-rank basis chart of the unary rank-one example. -/
def squareZeroChart : Marked.ChartIndex (sig := squareZeroSignature.{u})
    (fun _ => 1) (fun _ => 1) := fun _ => (OrderIso.refl (Fin 1)).toOrderEmbedding

/-- The actual unique unary primitive coordinate on the equal-rank chart. -/
def squareZeroChartVariable : Marked.ChartVariable squareZeroChart.{u} :=
  .inr ⟨.inl PUnit.unit, 0, fun _ => 0⟩

/-- Every independent chart variable is the unary scalar coefficient. -/
theorem squareZeroChartVariable_unique (z : Marked.ChartVariable squareZeroChart.{u}) :
    z = squareZeroChartVariable := by
  rcases z with z | ⟨e, b, a⟩
  · obtain ⟨s, b, j, outside⟩ := z
    exact (outside ⟨j, rfl⟩).elim
  · cases e with
    | inr q => exact nomatch q
    | inl f =>
      cases f
      have hb : b = 0 := Subsingleton.elim _ _
      have ha : a = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
      subst b
      subst a
      rfl

/-- On the actual rank-one free coefficient module a unary primitive
with coefficient z is exactly the linear operator z times the identity. -/
theorem unaryLinear_freeRankOne {R : Type u} [CommRing R] (z : R) :
    unaryLinear (Marked.freeStructure (sig := squareZeroSignature.{u}) (fun _ => 1) R
      (fun _ => z)) = z • LinearMap.id := by
  apply (Marked.freeBasis (sig := squareZeroSignature.{u}) (fun _ => 1) R PUnit.unit).ext
  intro j
  have value := unaryLinear_apply
    (Marked.freeStructure (sig := squareZeroSignature.{u}) (fun _ => 1) R (fun _ => z))
    (fun i => Marked.freeBasis (sig := squareZeroSignature.{u}) (fun _ => 1) R i.1 j)
  refine value.trans ?_
  apply funext
  intro b
  refine (Marked.operationOfCoefficients_basis (sig := squareZeroSignature.{u})
    (fun _ => 1) R (squareZeroSignature.totalArity PUnit.unit)
    (fun _ _ => z) b (fun _ => j)).trans ?_
  have hb : b = j := Subsingleton.elim _ _
  subst b
  change z = z * (Marked.freeBasis (sig := squareZeroSignature.{u})
    (fun _ => 1) R PUnit.unit j) j
  rw [Marked.freeBasis_apply, Pi.single_eq_same, mul_one]

/-- The written rank-one unary Law cuts out z² = 0 on its actual free
coefficient realization, including all test algebras. -/
theorem squareZero_freeRankOne_iff {k R : Type u} [CommRing k] [CommRing R]
    (c : k →+* R) (z : R) :
    ((squareZeroLaws k).polynomialLaw PUnit.unit).Holds c
      (Marked.freeStructure (sig := squareZeroSignature.{u}) (fun _ => 1) R (fun _ => z)) ↔
        z ^ 2 = 0 := by
  rw [squareZero_polynomialLaw_iff, unaryLinear_freeRankOne]
  constructor
  · intro h
    have value := congrFun (LinearMap.congr_fun h (fun _ => (1 : R))) (0 : Fin 1)
    change z * (z * 1) = 0 at value
    simpa only [mul_one, pow_two] using value
  · intro h
    apply LinearMap.ext
    intro m
    apply funext
    intro j
    change z * (z * m j) = 0
    rw [← mul_assoc, ← pow_two, h, zero_mul]

/-- The actual normalized chart assignment satisfies precisely the
square-zero condition on its single primitive coefficient. -/
private theorem squareZeroAssignment_satisfies_iff {k R : Type u}
    [CommRing k] [CommRing R] [Algebra k R] (v : Marked.ChartVariable squareZeroChart.{u} → R) :
    (Marked.dataOfAssignment k squareZeroChart v).Satisfies (squareZeroLaws k)
      (algebraMap k R) ↔ v squareZeroChartVariable ^ 2 = 0 := by
  have const : v = fun _ => v squareZeroChartVariable := by
    funext x
    rw [squareZeroChartVariable_unique x]
  rw [const]
  change (∀ i : PEmpty, _) ∧
    (∀ i : PUnit, ((squareZeroLaws k).polynomialLaw i).Holds (algebraMap k R)
      (Marked.freeStructure (fun _ => 1) R (fun _ => v squareZeroChartVariable))) ↔ _
  constructor
  · intro h
    exact (squareZero_freeRankOne_iff (algebraMap k R) _).mp (h.2 PUnit.unit)
  · intro h
    constructor
    · intro i
      exact nomatch i
    · intro i
      cases i
      exact (squareZero_freeRankOne_iff (algebraMap k R) _).mpr h

/-- The native universal chart coefficient is square zero because the
original universal free realization satisfies its written Law. -/
theorem squareZeroChartGenerator_square (k : Type u) [CommRing k] :
    Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k)
      squareZeroChartVariable ^ 2 = 0 := by
  let B := Marked.ChartRing (fun _ => 1) squareZeroChart (squareZeroLaws k)
  let D := Marked.realizationOfChartHom k squareZeroChart (squareZeroLaws k) (AlgHom.id k B)
  exact (squareZeroAssignment_satisfies_iff
    (Marked.assignmentOfChartHom k squareZeroChart (squareZeroLaws k) (AlgHom.id k B))).mp
      D.property.2

/-- The original polynomial quotient parameter is square zero. -/
theorem squareZeroParameter_square (k : Type u) [CommRing k] :
    (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))) Polynomial.X) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Evaluate the native chart at the explicit nilpotent polynomial parameter. -/
private def squareZeroChartToExplicit (k : Type u) [CommRing k] :
    Marked.ChartRing (fun _ => 1) squareZeroChart (squareZeroLaws k) →ₐ[k]
      (Polynomial k ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))) :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval (fun _ => Ideal.Quotient.mk _ Polynomial.X))
    ((Marked.dataOfAssignment_satisfies_iff k squareZeroChart (squareZeroLaws k) _).mp
      ((squareZeroAssignment_satisfies_iff _).mpr (squareZeroParameter_square k)))

/-- The forward ring comparison retains every actual unary generator. -/
private theorem squareZeroChartToExplicit_generator (k : Type u) [CommRing k]
    (z : Marked.ChartVariable squareZeroChart.{u}) :
    squareZeroChartToExplicit k
      (Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k) z) =
        Ideal.Quotient.mk _ Polynomial.X := by
  exact MvPolynomial.aeval_X _ _

/-- Evaluate the explicit polynomial parameter at the actual universal
unary coefficient of the original Law quotient chart. -/
private def squareZeroExplicitToChart (k : Type u) [CommRing k] :
    (Polynomial k ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))) →ₐ[k]
      Marked.ChartRing (fun _ => 1) squareZeroChart (squareZeroLaws k) := by
  refine Ideal.Quotient.liftₐ _ (Polynomial.aeval
    (Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k)
      squareZeroChartVariable)) ?_
  change Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k)) ≤
    RingHom.ker (Polynomial.aeval
      (Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k)
        squareZeroChartVariable)).toRingHom
  apply Ideal.span_le.mpr
  rintro p (rfl : p = Polynomial.X ^ 2)
  change Polynomial.aeval _ (Polynomial.X ^ 2) = 0
  rw [map_pow, Polynomial.aeval_X, squareZeroChartGenerator_square]

/-- The actual universal coefficient maps identify the native residual
quotient ring with the explicit polynomial square-zero quotient. -/
def squareZeroChartRingEquiv (k : Type u) [CommRing k] :
    Marked.ChartRing (fun _ => 1) squareZeroChart (squareZeroLaws k) ≃ₐ[k]
      (Polynomial k ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial k))) := by
  refine AlgEquiv.ofAlgHom (squareZeroChartToExplicit k) (squareZeroExplicitToChart k) ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change squareZeroChartToExplicit k
      (Polynomial.aeval _ Polynomial.X) = Ideal.Quotient.mk _ Polynomial.X
    rw [Polynomial.aeval_X, squareZeroChartToExplicit_generator]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro z
    change squareZeroExplicitToChart k
      (squareZeroChartToExplicit k
        (Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k) z)) = _
    rw [squareZeroChartToExplicit_generator]
    change Polynomial.aeval _ Polynomial.X = _
    rw [Polynomial.aeval_X]
    exact congrArg (Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k))
      (squareZeroChartVariable_unique z).symm

/-- The native residual quotient's primitive coefficient is the explicit
nilpotent parameter under the constructed algebra isomorphism. -/
theorem squareZeroChartRingEquiv_generator (k : Type u) [CommRing k]
    (z : Marked.ChartVariable squareZeroChart.{u}) :
    squareZeroChartRingEquiv k
      (Marked.chartGenerator (fun _ => 1) squareZeroChart (squareZeroLaws k) z) =
        Ideal.Quotient.mk _ Polynomial.X := squareZeroChartToExplicit_generator k z


/-- The explicit square-zero coefficient chart is the original residual
quotient chart, as an actual scheme over the original coefficient spectrum. -/
def squareZeroChartSchemeIso (k : Type u) [CommRing k] :
    Over.mk (Marked.chartBase (squareZeroLaws k) (fun _ => 1) (fun _ => 1) squareZeroChart) ≅
      Over.mk (squareZeroSchemeBase k) := by
  refine Over.isoMk
    (Scheme.Spec.mapIso (squareZeroChartRingEquiv k).symm.toRingEquiv.toCommRingCatIso.op) ?_
  change Spec.map (CommRingCat.ofHom (squareZeroChartRingEquiv k).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k _)) =
      Spec.map (CommRingCat.ofHom (algebraMap k _))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact (squareZeroChartRingEquiv k).symm.commutes r

/-- The sole equal-rank chart covers the entire native based-realization scheme. -/
private def squareZeroBasedChartIso (k : Type u) [CommRing k] :
    Over.mk (Marked.chartBase (squareZeroLaws k) (fun _ => 1) (fun _ => 1) squareZeroChart) ≅
      Over.mk (basedSchemeBase (squareZeroLaws k) (fun _ => 1)) := by
  let f := Marked.chartInclusion (squareZeroLaws k) (fun _ => 1) (fun _ => 1) squareZeroChart
  haveI : IsOpenImmersion f := inferInstanceAs
    (IsOpenImmersion ((Marked.markedGlueData (squareZeroLaws k) (fun _ => 1) (fun _ => 1)).ι
      squareZeroChart))
  haveI : Surjective f := by
    refine ⟨fun x => ?_⟩
    obtain ⟨J, y, hy⟩ := (Marked.markedGlueData (squareZeroLaws k) (fun _ => 1)
      (fun _ => 1)).ι_jointly_surjective x
    have hJ : J = squareZeroChart := by
      funext s
      apply OrderEmbedding.range_inj.mp
      rw [Set.range_eq_univ.mpr (Finite.surjective_of_injective (J s).injective),
        Set.range_eq_univ.mpr (Finite.surjective_of_injective (squareZeroChart s).injective)]
    subst J
    exact ⟨y, hy⟩
  haveI : IsIso f := (isIso_iff_isOpenImmersion_and_surjective f).mpr
    ⟨inferInstance, inferInstance⟩
  exact Over.isoMk (asIso f)
    (Marked.chartInclusion_base (squareZeroLaws k) (fun _ => 1) (fun _ => 1) squareZeroChart)

/-- The native based-realization scheme in Example 6.8 is precisely
Spec(k[z]/z²) as an actual scheme over Spec k. -/
def squareZeroBasedSchemeIso (k : Type u) [CommRing k] :
    Over.mk (basedSchemeBase (squareZeroLaws k) (fun _ => 1)) ≅
      Over.mk (squareZeroSchemeBase k) :=
  (squareZeroBasedChartIso k).symm ≪≫ squareZeroChartSchemeIso k

/-- On the unique native basis chart the actual scheme comparison is the
spectrum map of the constructed coefficient algebra isomorphism. -/
theorem squareZeroBasedSchemeIso_onChart (k : Type u) [CommRing k] :
    (Over.homMk (Marked.chartInclusion (squareZeroLaws k) (fun _ => 1) (fun _ => 1)
      squareZeroChart) (Marked.chartInclusion_base (squareZeroLaws k) (fun _ => 1)
        (fun _ => 1) squareZeroChart)) ≫ (squareZeroBasedSchemeIso k).hom =
      (squareZeroChartSchemeIso k).hom := by
  change (squareZeroBasedChartIso k).hom ≫
    ((squareZeroBasedChartIso k).inv ≫ (squareZeroChartSchemeIso k).hom) = _
  rw [Iso.hom_inv_id_assoc]

/-- The scheme comparison has its actual chart formula on every test
scheme, retaining the original coefficient map and the unary scalar. -/
theorem squareZeroBasedSchemeIso_point_onChart (k : Type u) [CommRing k]
    {T : Over (Spec (CommRingCat.of k))}
    (f : T ⟶ Over.mk (Marked.chartBase (squareZeroLaws k) (fun _ => 1) (fun _ => 1)
      squareZeroChart)) :
    f ≫ (Over.homMk (Marked.chartInclusion (squareZeroLaws k) (fun _ => 1) (fun _ => 1)
      squareZeroChart) (Marked.chartInclusion_base (squareZeroLaws k) (fun _ => 1)
        (fun _ => 1) squareZeroChart)) ≫ (squareZeroBasedSchemeIso k).hom =
      f ≫ (squareZeroChartSchemeIso k).hom := by
  rw [squareZeroBasedSchemeIso_onChart]

/-- Two linear endomorphisms of a free rank-one scalar module commute.
This elementary coefficient lemma supplies the actual sheaf calculation. -/
private theorem linearEnd_scalar_commute {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) (f g : M →ₗ[R] M) (m : M) :
    f (g m) = g (f m) := by
  let F := (e.toLinearMap.comp f).comp e.symm.toLinearMap
  let G := (e.toLinearMap.comp g).comp e.symm.toLinearMap
  have scalar (h : R →ₗ[R] R) (r : R) : h r = r * h 1 := by
    simpa only [smul_eq_mul, mul_one] using h.map_smul r (1 : R)
  have comm : F (G (e m)) = G (F (e m)) := by
    calc
      F (G (e m)) = G (e m) * F 1 := scalar F _
      _ = (e m * G 1) * F 1 := congrArg (fun r => r * F 1) (scalar G _)
      _ = (e m * F 1) * G 1 := by ring
      _ = F (e m) * G 1 := congrArg (fun r => r * G 1) (scalar F _).symm
      _ = G (F (e m)) := (scalar G _).symm
  change e (f (e.symm (e (g (e.symm (e m)))))) =
    e (g (e.symm (e (f (e.symm (e m)))))) at comm
  simp only [LinearEquiv.symm_apply_apply] at comm
  exact e.injective comm

/-- Actual endomorphisms of the free line sheaf commute on any scheme,
including non-affine and nonreduced test schemes. -/
theorem freeLine_endomorphisms_commute (T : Scheme.{u})
    (f g : Marked.freeModuleSheaf T 1 ⟶ Marked.freeModuleSheaf T 1) :
    f ≫ g = g ≫ f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let e := (freeModuleSheafSectionsEquiv T U.unop 1).trans
    (LinearEquiv.funUnique (Fin 1) Γ(T, U.unop) Γ(T, U.unop))
  exact linearEnd_scalar_commute e (g.val.app U).hom (f.val.app U).hom m

/-- A carrier equipped with a rank-one frame has commuting actual sheaf
endomorphisms; this transports only the established free-line statement. -/
theorem framedLine_endomorphisms_commute {T : Scheme.{u}} {M : T.Modules}
    (e : Marked.freeModuleSheaf T 1 ≅ M) (f g : M ⟶ M) : f ≫ g = g ≫ f := by
  apply (cancel_epi e.hom).mp
  apply (cancel_mono e.inv).mp
  have h := freeLine_endomorphisms_commute T (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- Commutation with the actual unary sheaf operator is precisely the
operation-preservation diagram needed for the original unary primitive. -/
private theorem unary_operation_preserves_of_commute {T : Scheme.{u}}
    (A : SchemeTensorStructure T squareZeroSignature.{u})
    (h : ∀ s, A.carrier s ⟶ A.carrier s)
    (comm : unaryEndomorphism A ≫ h PUnit.unit = h PUnit.unit ≫ unaryEndomorphism A) :
    A.total PUnit.unit ≫ h PUnit.unit =
      tensorModulesMap h [PUnit.unit] ≫ A.total PUnit.unit := by
  have total : A.total PUnit.unit =
      (tensorModuleRightUnit (A.carrier PUnit.unit)).hom ≫ unaryEndomorphism A := by
    rw [unaryEndomorphism_eq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [total]
  change ((tensorModuleRightUnit (A.carrier PUnit.unit)).hom ≫ unaryEndomorphism A) ≫
      h PUnit.unit =
    tensorModuleMap (h PUnit.unit) (𝟙 (unitModule T)) ≫
      ((tensorModuleRightUnit (A.carrier PUnit.unit)).hom ≫ unaryEndomorphism A)
  rw [← Category.assoc (tensorModuleMap _ _), tensorModuleRightUnit_naturality]
  rw [Category.assoc, comm, Category.assoc]

/-- Changing a rank-one frame preserves the marked isomorphism class
because every actual free-line endomorphism commutes with its unary operator. -/
theorem squareZeroBasedPoint_changeFrame {k : Type u} [CommRing k] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (E : Marked.SchemeBasedRealization (squareZeroLaws k) (fun _ => 1) b)
    (g : ∀ _s, Aut (Marked.freeModuleSheaf T 1)) :
    basedPoint (squareZeroLaws k) (fun _ => 1)
      (changeBasedFrame (squareZeroLaws k) (fun _ => 1) E g) =
      basedPoint (squareZeroLaws k) (fun _ => 1) E := by
  let e := fun s => (E.basis s).symm ≪≫ g s ≪≫ E.basis s
  let i : E.realization.obj ≅ E.realization.obj :=
    SchemeTensorStructure.isoOfCarrierIso e
      (fun op => by
        cases op
        apply unary_operation_preserves_of_commute E.realization.obj (fun s => (e s).hom)
        exact framedLine_endomorphisms_commute (E.basis PUnit.unit) _ _)
      (fun q => nomatch q)
  have markedIso : basedMarkedRealization (squareZeroLaws k) (fun _ => 1) E ≅
      basedMarkedRealization (squareZeroLaws k) (fun _ => 1)
        (changeBasedFrame (squareZeroLaws k) (fun _ => 1) E g) :=
    Marked.schemeMarkedIsoMk (squareZeroLaws k) (fun _ => 1) (fun _ => 1) _ _ i
      (fun s => by
        change (E.basis s).hom ≫ ((E.basis s).inv ≫ (g s).hom ≫ (E.basis s).hom) =
          (g s).hom ≫ (E.basis s).hom
        rw [Iso.hom_inv_id_assoc])
  exact (basedPoint_eq_of_markedIso (squareZeroLaws k) (fun _ => 1) E _ markedIso).symm

/-- Every point of the native rank-one based scheme is the coefficient
point of an actual sheaf realization with its actual chosen frame. -/
private theorem squareZeroBasedPoint_surjective {k : Type u} [CommRing k]
    {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase (squareZeroLaws k) (fun _ => 1))) :
    ∃ E : Marked.SchemeBasedRealization (squareZeroLaws k) (fun _ => 1) b,
      basedPoint (squareZeroLaws k) (fun _ => 1) E = x := by
  let Q := Quotient (isIsomorphicSetoid
    (Marked.SchemeMarkedRealization (squareZeroLaws k) (fun _ => 1) (fun _ => 1) b))
  let pointEquiv := Marked.markedSchemePointEquiv (squareZeroLaws k) (fun _ => 1)
    (fun _ => 1) T b
  let q : Q := (equivShrink Q).symm (pointEquiv x)
  let A := q.out
  have basisIso (s : squareZeroSignature.SortType) : IsIso (A.obj.marking s) := by
    haveI : Epi (A.obj.marking s) := A.property s
    exact MinimalScheme.isIso_of_epi_of_finiteLocallyFreeOfRank _
      (Marked.freeModuleSheaf_finiteLocallyFreeOfRank T 1)
      (A.obj.realization.property.1 s)
  let E : Marked.SchemeBasedRealization (squareZeroLaws k) (fun _ => 1) b :=
    ⟨A.obj.realization, fun s => @asIso _ _ _ _ (A.obj.marking s) (basisIso s)⟩
  have marked : basedMarkedRealization (squareZeroLaws k) (fun _ => 1) E = A := by
    apply ObjectProperty.FullSubcategory.ext
    rfl
  refine ⟨E, ?_⟩
  unfold basedPoint
  apply pointEquiv.injective
  rw [Equiv.apply_symm_apply]
  rw [marked]
  change (equivShrink Q).toFun (Quotient.mk _ q.out) = pointEquiv x
  rw [Quotient.out_eq]
  exact (equivShrink Q).apply_symm_apply (pointEquiv x)

/-- Rank-one conjugation fixes every actual coefficient point on every
scheme over the original ground ring. -/
theorem squareZeroBasedAction_points {k : Type u} [CommRing k] {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (x : Over.mk b ⟶ Over.mk (basedSchemeBase (squareZeroLaws k) (fun _ => 1)))
    (g : Over.mk b ⟶ (frameGroup (k := k) (sig := squareZeroSignature) (fun _ => 1)).X) :
    CartesianMonoidalCategory.lift x g ≫ (basedAction (squareZeroLaws k) (fun _ => 1)).action = x := by
  obtain ⟨E, hE⟩ := squareZeroBasedPoint_surjective b x
  let gs := fun s => (freeSheafAutomorphismEquiv T 1).symm
    (frameGroupPoints (sig := squareZeroSignature) (fun _ => 1) (Over.mk b) g s)
  have hg : frameGroupPoint (sig := squareZeroSignature) (fun _ => 1) b gs = g := by
    unfold frameGroupPoint
    apply (frameGroupPoints (sig := squareZeroSignature) (fun _ => 1) (Over.mk b)).injective
    rw [Equiv.apply_symm_apply]
    funext s
    exact (freeSheafAutomorphismEquiv T 1).apply_symm_apply _
  have h := basedAction_onFrames (squareZeroLaws k) (fun _ => 1) E gs
  rw [squareZeroBasedPoint_changeFrame, hE, hg] at h
  exact h

/-- The native matrix-conjugation action on the actual rank-one Law
quotient scheme is the trivial action, including nilpotent coefficients. -/
theorem squareZeroBasedAction_trivial (k : Type u) [CommRing k] :
    (basedAction (squareZeroLaws k) (fun _ => 1)).action =
      CartesianMonoidalCategory.fst
        (Over.mk (basedSchemeBase (squareZeroLaws k) (fun _ => 1)))
        (frameGroup (k := k) (sig := squareZeroSignature) (fun _ => 1)).X := by
  let X := Over.mk (basedSchemeBase (squareZeroLaws k) (fun _ => 1))
  let G := frameGroup (k := k) (sig := squareZeroSignature) (fun _ => 1)
  have h := squareZeroBasedAction_points (X ⊗ G.X).hom
    (CartesianMonoidalCategory.fst X G.X) (CartesianMonoidalCategory.snd X G.X)
  rw [CartesianMonoidalCategory.lift_fst_snd] at h
  exact (Category.id_comp (basedAction (squareZeroLaws k) (fun _ => 1)).action).symm.trans h

/-- The constructed actual coefficient-scheme isomorphism intertwines
the native frame action with the explicit trivial rank-one scalar action. -/
theorem squareZeroBasedSchemeIso_equivariant (k : Type u) [CommRing k] :
    ((squareZeroBasedSchemeIso k).hom ⊗ₘ
        𝟙 (frameGroup (k := k) (sig := squareZeroSignature) (fun _ => 1)).X) ≫
      (trivialAction (frameGroup (k := k) (sig := squareZeroSignature) (fun _ => 1))
        (Over.mk (squareZeroSchemeBase k))).action =
      (basedAction (squareZeroLaws k) (fun _ => 1)).action ≫ (squareZeroBasedSchemeIso k).hom := by
  rw [squareZeroBasedAction_trivial]
  exact CartesianMonoidalCategory.tensorHom_fst _ _

end
end SHIGURE.RealizationFamilies.Quotient.Examples
