import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport

/-! # Coefficient change for bounded primitive families

Proposition 7.9's typed coefficient coordinates commute with arbitrary coefficient
ring homomorphisms. Degree preservation uses the support of the actual mapped
polynomial, including when coefficients disappear. Semantic base change is the
independently defined restriction on all coefficient algebras.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Support containment proves degree preservation under every coefficient map;
this API lemma also applies to infinite variable types and zero coefficient rings. -/
theorem map_mem_restrictTotalDegree {I : Type u} {d : ℕ} (f : R →+* S)
    {p : MvPolynomial I R} (hp : p ∈ MvPolynomial.restrictTotalDegree I R d) :
    MvPolynomial.map f p ∈ MvPolynomial.restrictTotalDegree I S d := by
  intro ν hν
  exact hp (MvPolynomial.support_map_subset f p hν)

/-- The monomial-coordinate equivalence commutes with coefficient change at every
bounded coordinate, with vanishing coefficients outside the degree condition. -/
theorem boundedPolynomialEquiv_map (I : Type u) [Finite I] (d : ℕ)
    (f : R →+* S) (x : BoundedMonomial I d → R) :
    MvPolynomial.map f (boundedPolynomialEquiv R I d x).val =
      (boundedPolynomialEquiv S I d (fun ν => f (x ν))).val := by
  apply MvPolynomial.ext
  intro ν
  rw [MvPolynomial.coeff_map]
  by_cases hν : ν.sum (fun _ e => e) ≤ d
  · rw [show coeff ν (boundedPolynomialEquiv R I d x).val = x ⟨ν, hν⟩ from
      boundedPolynomialEquiv_coeff R I d x ⟨ν, hν⟩]
    exact (boundedPolynomialEquiv_coeff S I d (fun μ => f (x μ)) ⟨ν, hν⟩).symm
  · rw [boundedPolynomialEquiv_coeff_outside R I d x ν hν,
      boundedPolynomialEquiv_coeff_outside S I d (fun μ => f (x μ)) ν hν,
      map_zero]

variable {sig : Signature.{u}} {rank : sig.SortType → ℕ}
  (d : PrimitiveDegreeBounds sig)

/-- Each primitive's original degree bound survives the actual polynomial map. -/
theorem CoefficientStructure.HasDegreeBounds.map {C : CoefficientStructure R sig rank}
    (hC : C.HasDegreeBounds d) (f : R →+* S) : (C.map f).HasDegreeBounds d :=
  ⟨fun op j => map_mem_restrictTotalDegree f (hC.1 op j),
    fun q j => map_mem_restrictTotalDegree f (hC.2 q j)⟩

/-- Typed coefficient arrays assemble into exactly the existing coefficient
transport, with each primitive retaining its arity and output coordinate. -/
theorem boundedCoefficientStructure_map (f : R →+* S)
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    boundedCoefficientStructure d (fun i => f (c i)) =
      (boundedCoefficientStructure d c).map f := by
  apply CoefficientStructure.ext
  · funext op j
    exact (boundedPolynomialEquiv_map _ (d.total op) f
      (fun ν => c (.inl ⟨op, j, ν⟩))).symm
  · funext q j
    exact (boundedPolynomialEquiv_map _ (d.quantity q) f
      (fun ν => c (.inr ⟨q, j, ν⟩))).symm

/-- Generic extraction shows that independent semantic base change preserves
exactly the degree bounds of the original natural primitive family. -/
theorem NaturalStructure.HasDegreeBounds.baseChange {A : NaturalStructure R sig rank}
    (hA : A.HasDegreeBounds d) (f : R →+* S) : (A.baseChange f).HasDegreeBounds d := by
  change (A.baseChange f).coefficients.HasDegreeBounds d
  rw [NaturalStructure.coefficients_baseChange]
  exact CoefficientStructure.HasDegreeBounds.map d hA f

/-- Public evaluation API for the bounded primitive equivalence: it evaluates the
assembled polynomials through the independent polynomial correspondence. -/
theorem boundedPrimitivePolynomialEquiv_val
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    (boundedPrimitivePolynomialEquiv d c).val =
      (boundedCoefficientStructure d c).toNatural := rfl

/-- Proposition 7.9's correspondence intertwines entrywise ring maps with the
independently defined semantic base change on all coefficient algebras. -/
theorem boundedPrimitivePolynomialEquiv_baseChange (f : R →+* S)
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    (boundedPrimitivePolynomialEquiv d (fun i => f (c i))).val =
      (boundedPrimitivePolynomialEquiv d c).val.baseChange f := by
  rw [boundedPrimitivePolynomialEquiv_val, boundedPrimitivePolynomialEquiv_val,
    boundedCoefficientStructure_map, CoefficientStructure.toNatural_map]

/-- Inverse bounded coefficient extraction commutes with the polynomial map at
all original typed coordinates. -/
theorem boundedCoefficientStructureEquiv_symm_map (f : R →+* S)
    (C : {C : CoefficientStructure R sig rank // C.HasDegreeBounds d}) :
    (boundedCoefficientStructureEquiv d).symm
        ⟨C.val.map f, CoefficientStructure.HasDegreeBounds.map d C.property f⟩ =
      fun i => f ((boundedCoefficientStructureEquiv d).symm C i) := by
  funext i
  cases i with
  | inl v => exact MvPolynomial.coeff_map f (C.val.total v.1 v.2.1) v.2.2.val
  | inr v => exact MvPolynomial.coeff_map f (C.val.quantity v.1 v.2.1) v.2.2.val

/-- Inverse semantic coefficient extraction commutes with independent base change,
so every original coordinate is transported by the given ring homomorphism. -/
theorem boundedPrimitivePolynomialEquiv_symm_baseChange (f : R →+* S)
    (A : {A : NaturalStructure R sig rank // A.HasDegreeBounds d}) :
    (boundedPrimitivePolynomialEquiv d).symm
        ⟨A.val.baseChange f, NaturalStructure.HasDegreeBounds.baseChange d A.property f⟩ =
      fun i => f ((boundedPrimitivePolynomialEquiv d).symm A i) := by
  funext i
  cases i with
  | inl v =>
    rw [boundedPrimitivePolynomialEquiv_symm_total,
      boundedPrimitivePolynomialEquiv_symm_total, NaturalStructure.coefficients_baseChange]
    exact MvPolynomial.coeff_map f (A.val.coefficients.total v.1 v.2.1) v.2.2.val
  | inr v =>
    rw [boundedPrimitivePolynomialEquiv_symm_quantity,
      boundedPrimitivePolynomialEquiv_symm_quantity, NaturalStructure.coefficients_baseChange]
    exact MvPolynomial.coeff_map f (A.val.coefficients.quantity v.1 v.2.1) v.2.2.val

/-- Identity transport in the bounded correspondence evaluates the original array. -/
theorem boundedPrimitivePolynomialEquiv_baseChange_id
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    (boundedPrimitivePolynomialEquiv d c).val.baseChange (RingHom.id R) =
      (boundedPrimitivePolynomialEquiv d c).val :=
  NaturalStructure.baseChange_id _

/-- Successive typed coefficient changes agree with the composite ring map after
passing through the independent semantic correspondence. -/
theorem boundedPrimitivePolynomialEquiv_baseChange_comp (f : R →+* S) (g : S →+* T)
    (c : BoundedPrimitiveCoefficientIndex rank d → R) :
    ((boundedPrimitivePolynomialEquiv d c).val.baseChange f).baseChange g =
      (boundedPrimitivePolynomialEquiv d (fun i => g (f (c i)))).val := by
  rw [NaturalStructure.baseChange_comp]
  exact (boundedPrimitivePolynomialEquiv_baseChange d (g.comp f) c).symm

end SHIGURE.PolynomialRealizations
