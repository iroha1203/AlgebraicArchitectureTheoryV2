import Formal.SHIGURE.Part6.RepairObservation.Charts.Nilpotent
import Formal.SHIGURE.Part6.RepairObservation.Charts.Ring
import Formal.SHIGURE.Part6.RepairObservation.Charts.Solve
import Mathlib.RingTheory.AdjoinRoot

/-! # Testing the determinantal equations at a thick point

## Implementation notes

We identify the pair presentation of the dual numbers with the specified
polynomial quotient by giving both algebra maps on the generator. This lets
the rank-zero example test the actual augmented chart equations over every
coefficient ring, including the nonreduced base and the chart ring itself.
-/

noncomputable section

namespace SHIGURE.RepairCharts.ThickPoint

open DualNumber Polynomial Matrix

variable {k : Type*} [Field k]

/-- The dual numbers in Proposition 21.13 are precisely k[X] modulo X². -/
def presentation (k : Type*) [Field k] : AdjoinRoot (X ^ 2 : k[X]) ≃ₐ[k] k[ε] := by
  let f := (X ^ 2 : k[X])
  have he : f.eval₂ (Algebra.ofId k k[ε]) (ε : k[ε]) = 0 := by
    simp [f, pow_two]
  have hr : AdjoinRoot.root f * AdjoinRoot.root f = 0 := by
    have h := AdjoinRoot.eval₂_root f
    change (X ^ 2 : k[X]).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 at h
    rw [eval₂_pow, eval₂_X, pow_two] at h
    exact h
  let a := AdjoinRoot.liftAlgHom f (Algebra.ofId k k[ε]) (ε : k[ε]) he
  let z : {z : (k →ₐ[k] AdjoinRoot f) × AdjoinRoot f //
      z.2 * z.2 = 0 ∧ ∀ x, Commute z.2 (z.1 x)} :=
    ⟨(Algebra.ofId k _, AdjoinRoot.root f), hr, fun _ => Commute.all _ _⟩
  let b : k[ε] →ₐ[k] AdjoinRoot f := DualNumber.lift z
  have ha : a (AdjoinRoot.root f) = ε := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hb : b ε = AdjoinRoot.root f := DualNumber.lift_apply_eps z
  refine AlgEquiv.ofAlgHom a b ?_ ?_
  · apply DualNumber.algHom_ext
    exact (congrArg a hb).trans ha
  · apply AdjoinRoot.algHom_ext
    exact (congrArg b ha).trans hb

/-- The example satisfies the finite type hypothesis of Setting 21.11. -/
theorem finite_type (k : Type*) [Field k] : Algebra.FiniteType k k[ε] :=
  Algebra.FiniteType.of_surjective (presentation k).toAlgHom (presentation k).surjective

/-- The actual augmented matrix [0 ε] in the rank-zero example. -/
def system (k : Type*) [Field k] : Matrix Unit (Unit ⊕ Unit) k[ε] :=
  augment 0 (fun _ => ε)

/-- Over every coefficient ring the first minors of the augmented
matrix vanish exactly when ε is zero. -/
theorem chart_equation {S : Type*} [CommRing S] (f : k[ε] →+* S) :
    Vanishes ((system k).map f) 1 ↔ f ε = 0 := by
  rw [vanishes_one_iff]
  constructor
  · intro h
    exact congrArg (fun A => A () (Sum.inr ())) h
  · intro he
    ext i (j | j)
    · exact map_zero f
    · exact he

/-- Thus the rank-zero chart equation is necessary and sufficient
for the existence of a solution, also over a nonreduced target. -/
theorem chart_iff_solvable {S : Type*} [CommRing S] (f : k[ε] →+* S) :
    Vanishes ((system k).map f) 1 ↔ ∃ h : S, 0 * h = f ε :=
  (chart_equation f).trans (solve_iff f).symm

/-- The identity map of the nonreduced base fails the required equation. -/
theorem fails_on_base (k : Type*) [Field k] : ¬ Vanishes (system k) 1 := by
  intro h
  exact eps_ne_zero ((chart_equation (RingHom.id k[ε])).mp h)

/-- The distinguished coordinate ε occurs in the actual finite family
of tested first minors. -/
theorem eps_test (k : Type*) [Field k] : (ε : k[ε]) ∈ tests (system k) := by
  let p : Pivot Unit (Unit ⊕ Unit) 1 := ⟨fun _ => (), fun _ => Sum.inr ()⟩
  have h := det_mem_tests (system k) p (Nat.succ_le_succ (Nat.zero_le _))
  rw [det_fin_one] at h
  exact h

/-- Restriction from the nonreduced base to the constructed chart kills
ε, so the particular solution zero now works there. -/
theorem solves_on_chart (t : PrimeSpectrum k[ε]) :
    let φ := chartMap (tests (system k)) t
    Vanishes ((system k).map φ) 1 ∧ 0 * 0 = φ ε := by
  let φ := chartMap (tests (system k)) t
  have e : φ ε = 0 := (realizes_chart _ _).zero ε (eps_test k) ((mem_prime t ε).mpr fst_eps)
  exact ⟨(chart_equation φ).mpr e, (zero_mul _).trans e.symm⟩

/-- Two endomorphisms of the very same thick point. Projection to the
constant part meets the chart, whereas the identity fails its equations. -/
theorem realizes_pair (t : PrimeSpectrum k[ε]) :
    Realizes (tests (system k)) t
      ((algebraMap k k[ε]).comp (TrivSqZeroExt.fstHom k k k).toRingHom) ∧
    ¬ Realizes (tests (system k)) t (RingHom.id k[ε]) := by
  constructor
  · constructor
    · intro x _ hx
      exact (congrArg (algebraMap k k[ε]) ((mem_prime t x).mp hx)).trans (map_zero _)
    · intro x _ hx
      exact (isUnit_iff_ne_zero.mpr (mt (mem_prime t x).mpr hx)).map (algebraMap k k[ε])
  · intro h
    exact eps_ne_zero (h.zero ε (eps_test k) ((mem_prime t ε).mpr fst_eps))

/-- The empty pivot is valid precisely on the side where the
augmented minor actually vanishes, even with the same residue rank. -/
theorem pivot_pair (k : Type*) [Field k] :
    let p : Pivot Unit (Unit ⊕ Unit) 0 := ⟨Fin.elim0, Fin.elim0⟩
    let f := (algebraMap k k[ε]).comp (TrivSqZeroExt.fstHom k k k).toRingHom
    p.Valid ((system k).map f) ∧ ¬ p.Valid (system k) := by
  intro p f
  refine ⟨?_, fun h => fails_on_base k h.higher⟩
  apply (p.valid_zero_iff _).mpr
  apply (vanishes_one_iff _).mp
  exact (chart_equation f).mpr (map_zero (algebraMap k k[ε]))

end SHIGURE.RepairCharts.ThickPoint
