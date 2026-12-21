import Formal.SHIGURE.Part7.FiniteDetermination.ArtinSquareChain
import Formal.SHIGURE.Part7.FiniteDetermination.ArtinResidual
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareDescent

/-!
# Specified and variable observations in Example 23.4

## Implementation notes

Chapter 12 computes the residual via a homomorphism of extensions,
with coefficients in the conormal module of the reduction. We construct
the commutative square for the prescribed projection and identify both
formulas via the square-zero comparison on representatives.

We apply the Chapter 12 calculation to the repeated squaring example
at its first failure order. The last assertion of the example distinguishes
that residual from nonexistence of *all* lifts. For the linear case of the
preceding family `y = x^N`, the standard lift fails but the constant lift
of the same reduced point descends to the Law quotient.

Encoding a lift by an arbitrary map on the new quotient would allow
the observed coordinates to change. A morphism of extensions keeps
the prescribed ambient map visible throughout the calculation.
-/

noncomputable section
namespace SHIGURE.FiniteArtin

open IsLocalRing Algebra Algebra.Extension

universe u

namespace FirstFailure

variable {A : Type u} [CommRing A] {m J : Ideal A} {ν : ℕ}
  (k : Type u) [CommRing k] [Algebra k A]

/-- The presentation of the new Law quotient by the local observation ring. -/
def presentation (J : Ideal A) : Extension.{u} k (A ⧸ J) :=
  Extension.ofSurjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective

/-- The presentation kernel in Chapter 12 is precisely the localized
Law ideal used as the source of the leading residual. -/
theorem presentation_ker (J : Ideal A) : (presentation k J).ker = J := Ideal.mk_ker

/-- The actual square-zero extension of Example 23.4 at a positive order. -/
def reductionExtension (m : Ideal A) (ν : ℕ) : Extension.{u} k (A ⧸ m ^ ν) :=
  Extension.ofSurjective (transition k m ν) (transition_surjective k m ν)

/-- Scalars on the reduced test ring act through the prescribed Law point. -/
def reducedAction (h : J ≤ m ^ ν) : Algebra (A ⧸ J) (A ⧸ m ^ ν) :=
  (Ideal.Quotient.factorₐ k h).toAlgebra

/-- The standard upper projection lifts the reduced point obtained by
factoring through `A/J`, as a homomorphism of Chapter 12 extensions. -/
def standard (h : J ≤ m ^ ν) :
    letI := reducedAction k h
    (presentation k J).Hom (reductionExtension k m ν) := by
  letI := reducedAction k h
  exact ⟨Ideal.Quotient.mk (m ^ (ν + 1)), fun _ => rfl, fun _ => rfl⟩

/-- The given ambient lift uses the canonical upper projection on all
of the local ring, with no correction to the observations. -/
theorem standard_apply (h : J ≤ m ^ ν) (x : A) :
    letI := reducedAction k h
    (standard k h).toRingHom x = Ideal.Quotient.mk (m ^ (ν + 1)) x := rfl

/-- Identification of the leading class with the Chapter 12 primitive
residual on each relation of the localized ideal. -/
theorem residual_eq_chapter12 (hν : 1 ≤ ν) (h : J ≤ m ^ ν) (x : J) :
    letI := reducedAction k h
    (layerKernelEquiv k m ν (residual hν h (J.toCotangent x))).val =
      SquareZero.includeCoeff (E := reductionExtension k m ν) (transition_square k m hν)
        (Cotangent.map (standard k h) (Cotangent.mk (P := presentation k J)
          ⟨x.val, Ideal.Quotient.eq_zero_iff_mem.mpr x.property⟩)) := by
  letI := reducedAction k h
  rw [Cotangent.map_mk, SquareZero.includeCoeff_mk]
  rfl

/-- The nonzero map also appears directly in the Chapter 12 comparison.
A zero residual would force the fixed ambient lift to kill all of `J`. -/
theorem chapter12_residual_ne_zero (hν : 1 ≤ ν) (h : J ≤ m ^ ν)
    (hf : ¬ J ≤ m ^ (ν + 1)) :
    letI := reducedAction k h
    Cotangent.map (standard k h) ≠ 0 := by
  letI := reducedAction k h
  intro hz
  have he := SquareZero.ker_le_of_residual_zero
    (E := reductionExtension k m ν) (transition_square k m hν) (standard k h) hz
  apply hf
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (he (show x ∈ (presentation k J).ker from Ideal.Quotient.eq_zero_iff_mem.mpr hx))

end FirstFailure

open FirstFailure

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A]

/-- The leading residual of the actual repeated-squaring ideal is nonzero
at order `2^h` in the quotient of the two powers of the maximal ideal. -/
theorem squareChain_residual_ne_zero (k : Type u) [Field k] (h : ℕ) :
    residual (Nat.pow_pos (by decide : 0 < 2)) (squareChain_order k h).1 ≠ 0 :=
  residual_ne_zero (Nat.pow_pos (by decide : 0 < 2)) (squareChain_order k h).1
    (squareChain_order k h).2

/-- Chapter 12's conormal map for this same prescribed lift is nonzero. -/
theorem squareChain_chapter12 (k : Type u) [Field k] (h : ℕ) :
    letI := reducedAction k (squareChain_order k h).1
    Cotangent.map (standard k (squareChain_order k h).1) ≠ 0 :=
  chapter12_residual_ne_zero k (Nat.pow_pos (by decide : 0 < 2))
    (squareChain_order k h).1 (squareChain_order k h).2

/-- An alternative upper observation evaluating at the residue point
before returning scalars to the first-order quotient. -/
def constantLift (ρ : A →ₐ[k] k) : A →ₐ[k] A ⧸ maximalIdeal A ^ (1 + 1) :=
  (Ideal.Quotient.mkₐ k _).comp ((Algebra.ofId k A).comp ρ)

/-- The alternative and prescribed observations lift the same reduced point. -/
theorem constantLift_reduction (ρ : A →ₐ[k] k) :
    (transition k (maximalIdeal A) 1).comp (constantLift ρ) =
      Ideal.Quotient.mkₐ k (maximalIdeal A ^ 1) := by
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.mk (maximalIdeal A ^ 1) (algebraMap k A (ρ x)) =
    Ideal.Quotient.mk (maximalIdeal A ^ 1) x
  rw [Ideal.Quotient.eq, pow_one, ← residue_ker ρ, RingHom.mem_ker, map_sub,
    ρ.commutes, Algebra.algebraMap_self_apply, sub_self]

/-- At order one the prescribed failure coexists with a genuine different
lift of the reduced Law point. The observation changes by construction. -/
theorem alternative_lift (ρ : A →ₐ[k] k) {J : Ideal A} (h : J ≤ maximalIdeal A ^ 1)
    (hf : ¬ J ≤ maximalIdeal A ^ (1 + 1)) :
    ∃ g : (A ⧸ J) →ₐ[k] A ⧸ maximalIdeal A ^ (1 + 1),
      (transition k (maximalIdeal A) 1).comp g = Ideal.Quotient.factorₐ k h ∧
      g.comp (Ideal.Quotient.mkₐ k J) ≠ Ideal.Quotient.mkₐ k (maximalIdeal A ^ (1 + 1)) := by
  have hz : ∀ x ∈ J, constantLift ρ x = 0 := by
    intro x hx
    have hx' := h hx
    rw [pow_one, ← residue_ker ρ, RingHom.mem_ker] at hx'
    rw [constantLift, AlgHom.comp_apply, AlgHom.comp_apply, hx', map_zero, map_zero]
  refine ⟨Ideal.Quotient.liftₐ J (constantLift ρ) hz, ?_, ?_⟩
  · apply Ideal.Quotient.algHom_ext k
    rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, constantLift_reduction]
    rfl
  · rw [Ideal.Quotient.liftₐ_comp]
    intro he
    apply hf
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [he] at hz
    exact hz x hx

/-- Chapter 12 records both outcomes for the same reduced point. The
primitive residual is nonzero for the standard projection, whereas the
ambient map induced by a different lift has zero primitive residual. -/
theorem alternative_chapter12 (ρ : A →ₐ[k] k) {J : Ideal A} (h : J ≤ maximalIdeal A ^ 1)
    (hf : ¬ J ≤ maximalIdeal A ^ (1 + 1)) :
    letI := reducedAction k h
    Cotangent.map (standard k h) ≠ 0 ∧
    ∃ g : SquareZero.Lift (A ⧸ J) (reductionExtension k (maximalIdeal A) 1),
      Cotangent.map (SquareZero.induced (presentation k J) g) = 0 := by
  letI := reducedAction k h
  obtain ⟨g, hg, _⟩ := alternative_lift ρ h hf
  let g' : SquareZero.Lift (A ⧸ J) (reductionExtension k (maximalIdeal A) 1) :=
    ⟨g, fun x => DFunLike.congr_fun hg x⟩
  exact ⟨chapter12_residual_ne_zero k le_rfl h hf, g',
    SquareZero.induced_zero (presentation k J) g'⟩

/-- In the linear instance of the supplemental relation the fixed lift has
a nonzero residual and the reduced point still has another lift. -/
theorem hiddenPower_alternative (k : Type u) [Field k] :
    let S := hiddenPower k 1
    let J := S.residualIdeal 0
    let M := maximalIdeal (Stalk (0 : Fin 1 → k))
    ∃ h : J ≤ M ^ 1, residual (ν := 1) le_rfl h ≠ 0 ∧
      ∃ g : (Stalk (0 : Fin 1 → k) ⧸ J) →ₐ[k] Stalk (0 : Fin 1 → k) ⧸ M ^ (1 + 1),
        (transition k M 1).comp g = Ideal.Quotient.factorₐ k h ∧
        g.comp (Ideal.Quotient.mkₐ k J) ≠ Ideal.Quotient.mkₐ k (M ^ (1 + 1)) := by
  let a := powerOrigin k 1 Nat.zero_lt_one
  let M := maximalIdeal (Stalk (0 : Fin 1 → k))
  have h : (hiddenPower k 1).residualIdeal 0 ≤ M ^ 1 := by
    rw [pow_one]
    exact (hiddenPower k 1).residualIdeal_le_maximal a
  have hf : ¬ (hiddenPower k 1).residualIdeal 0 ≤ M ^ (1 + 1) :=
    fun hj => hiddenPower_fails k 1 Nat.zero_lt_one
      (((hiddenPower k 1).passes_iff a 1).mpr hj)
  let ρ := liftObservation (a := (0 : Fin 1 → k)) (AlgHom.id k k) 0 (fun _ => rfl)
  exact ⟨h, residual_ne_zero le_rfl h hf, alternative_lift ρ h hf⟩

end SHIGURE.FiniteArtin
