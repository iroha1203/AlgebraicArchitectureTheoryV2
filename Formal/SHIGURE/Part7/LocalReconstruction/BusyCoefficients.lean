import Formal.SHIGURE.Part7.LocalReconstruction.BusyGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientBaseChange

/-! # Coefficient changes of the reconstructed Busy records

## Implementation notes

The named comparisons of Example 8.15 form the actual discrete candidate
groupoid of Part 3. The local records recover that groupoid and the entire
candidate functor, including its affine coordinate points. To identify
this transport with restriction of observations we calculate every ambient
graph and the membership slots. Factorizations are unique on solutions.
-/

universe u

namespace SHIGURE.Reconstruction.Phase

open CategoryTheory ConstrainedChanges.PhaseLedger MvPolynomial

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Push the ledger constraint on two named coordinates through a ring map,
leaving all remaining coordinates free. -/
private theorem change_law {n : ℕ} (z c : Fin n) (p : Parameters R) (φ : R →+* S) :
    (⟨n, Ideal.span {C p.mu * (1 - C p.rho) * (X z - X c)}⟩ :
      Equation.Presentation R).change φ =
      ⟨n, Ideal.span {C (φ p.mu) * (1 - C (φ p.rho)) * (X z - X c)}⟩ := by
  rw [Equation.Presentation.change_singleton]
  simp only [map_mul, map_sub, map_one, map_C, map_X]

/-- The primitive Busy ideal is carried to the same equation with the new parameters. -/
theorem state_change (p : Parameters R) (φ : R →+* S) :
    (state p).change φ = state (Parameters.map R φ p) :=
  change_law (n := 3) 2 1 p φ

/-- The same coefficient formula holds for the input presentation with a free last slot. -/
theorem withInput_change (p : Parameters R) (φ : R →+* S) :
    (withInput p).change φ = withInput (Parameters.map R φ p) :=
  change_law (n := 4) 2 1 p φ

/-- Restriction of an ambient polynomial graph by its named coefficients. -/
private theorem changed {m n : ℕ} (φ : R →+* S)
    (p : Fin n → MvPolynomial (Fin m) R) (q : Fin n → MvPolynomial (Fin m) S)
    (h : ∀ j, MvPolynomial.map φ (p j) = q j) :
    (Polynomial.Graph.readPolynomial p).change φ = Polynomial.Graph.readPolynomial q := by
  apply (Polynomial.Graph.polynomialEquiv S (Fin m) (Fin n)).symm.injective
  change ((Polynomial.Graph.readPolynomial p).change φ).polynomial =
    (Polynomial.Graph.readPolynomial q).polynomial
  funext j
  rw [Polynomial.Graph.polynomial_change, Polynomial.Graph.polynomial_readPolynomial,
    Polynomial.Graph.polynomial_readPolynomial, h]

/-- The original application graph is restricted at every ambient slot. -/
theorem update_change (p : Parameters R) (φ : R →+* S) :
    (update p).change φ = update (Parameters.map R φ p) := by
  apply changed
  intro j
  fin_cases j <;> simp [map_delta]

/-- The ambient finish retains the image of every named coefficient. -/
theorem release_change (p : Parameters R) (φ : R →+* S) :
    (release p).change φ = release (Parameters.map R φ p) := by
  apply changed
  intro j
  fin_cases j <;> simp [map_mu, map_rho]

namespace Record

/-- All named comparisons in the original candidate groupoid are recovered. -/
def groupoidEquivalence (R : Type u) [CommRing R] : CandidateGroupoid R ≌ Discrete (Record R) :=
  Discrete.equivalence (equiv R)

/-- Transport the complete record along an arbitrary coefficient map. -/
def change (W : Record R) (φ : R →+* S) : Record S :=
  read (Candidate.map R φ W.assemble)

/-- The assembly square commutes with the original candidate map. -/
theorem assemble_change (W : Record R) (φ : R →+* S) :
    (W.change φ).assemble = Candidate.map R φ W.assemble := rfl

/-- Reading commutes with every coefficient map, including nonflat maps. -/
theorem change_read (c : Candidate R) (φ : R →+* S) :
    (read c).change φ = read (Candidate.map R φ c) := rfl

/-- Unit transport fixes every finite slot, including each restricted graph. -/
theorem change_id (W : Record R) : W.change (RingHom.id R) = W :=
  W.read_assemble

/-- Composite transport recovers the complete record over the final ring. -/
theorem change_comp (W : Record R) (φ : R →+* S) (ψ : S →+* T) :
    (W.change φ).change ψ = W.change (ψ.comp φ) := rfl

/-- Each parameter is mapped, whether or not its contribution to an operation vanishes. -/
theorem change_slot (W : Record R) (φ : R →+* S) (i : Fin 3) :
    (W.change φ).raw.slots.value i = φ (W.raw.slots.value i) := by
  fin_cases i <;> rfl

/-- Membership is the original observation at the corresponding restricted test algebra. -/
theorem change_membership (W : Record R) (φ : R →+* S) (A : CommAlgCat.{u} S)
    (x : Fin 3 → A) :
    (W.change φ).raw.membership.value ⟨A, x⟩ ↔
      W.raw.membership.value ⟨Polynomial.Graph.restrictTest φ A, x⟩ := by
  rw [Raw.law_iff, Raw.law_iff]
  rfl

/-- All six given ambient operations and observations are restricted independently. -/
theorem change_ambient (W : Record R) (φ : R →+* S) :
    W.raw.start.change φ = (W.change φ).raw.start ∧
    W.raw.idle.change φ = (W.change φ).raw.idle ∧
    W.raw.busy.change φ = (W.change φ).raw.busy ∧
    W.raw.stop.change φ = (W.change φ).raw.stop ∧
    W.raw.idleRead.change φ = (W.change φ).raw.idleRead ∧
    W.raw.busyRead.change φ = (W.change φ).raw.busyRead := by
  rw [W.raw.start_eq, W.raw.idle_eq, W.raw.busy_eq, W.raw.stop_eq,
    W.raw.idleRead_eq, W.raw.busyRead_eq]
  refine ⟨?_, ?_, update_change _ φ, release_change _ φ, ?_, ?_⟩
  · change (acquire R).change φ = acquire S
    apply changed
    intro j
    fin_cases j <;> simp
  · change (idleUpdate (parameters W.raw.slots)).change φ =
      idleUpdate (Parameters.map R φ (parameters W.raw.slots))
    apply changed
    intro j
    fin_cases j <;> simp [map_delta]
  · change (observeIdle R).change φ = observeIdle S
    exact changed φ _ _ (fun j => by simp)
  · change (observeBusy R).change φ = observeBusy S
    exact changed φ _ _ (fun j => by simp)

/-- The conditional application graph on solutions retains the original ambient
values on every new test. This also fixes each negative graph observation. -/
theorem change_busy (W : Record R) (φ : R →+* S) (A : CommAlgCat.{u} S)
    (x : (withInput (parameters (W.change φ).raw.slots)).Point A) :
    ((W.change φ).busy.app A x).val =
      W.raw.busy.app (Polynomial.Graph.restrictTest φ A) x.val := by
  rw [← (W.change φ).busy_factor, ← (W.change_ambient φ).2.2.1, Polynomial.Graph.app_change]

/-- The affine points of Example 8.15 recover the local records naturally at
every test, with all three named parameters retained. -/
theorem candidate_points (k : Type u) [CommRing k] :
    ∃ e : ∀ (A : Type u) [CommRing A] [Algebra k A],
      (CandidateRing k →ₐ[k] A) ≃ Record A,
      ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
        (f : A →ₐ[k] B) (q : CandidateRing k →ₐ[k] A),
          e B (f.comp q) = (e A q).change f.toRingHom := by
  obtain ⟨e, he⟩ := candidate_points_natural k
  refine ⟨fun A _ _ => (e A).trans (equiv A), ?_⟩
  intro A B _ _ _ _ f q
  exact congrArg read (he A B f q)

end Record

end

end SHIGURE.Reconstruction.Phase
