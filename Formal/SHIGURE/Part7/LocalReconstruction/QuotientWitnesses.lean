import Formal.SHIGURE.Part7.LocalReconstruction.QuotientExamples
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientLinear

/-! # Positive and negative observations on equation carriers

## Implementation notes

For Theorem 22.2a(3), on the whole integral line the representative of the identity is unique.
The origin calculation in `QuotientExamples` allows multiple representatives.
A second test asks which ambient linear graphs send the line to the origin.
A final test fixes the equations before choosing the membership observation.
-/

namespace SHIGURE.Reconstruction.Equation.Witnesses

open MvPolynomial
open Polynomial (LinearGraph)

noncomputable section

/-- The integral line with no equations. -/
abbrev line : Presentation ℤ := ⟨1, ⊥⟩

/-- A representative of the unrestricted identity has no freedom to change
the coefficient of the variable, even by adding a higher degree term. -/
theorem representative_iff (p : Fin 1 → MvPolynomial (Fin 1) ℤ) :
    (Graph.identity line).Represents p ↔ ∀ j, p j = X j := by
  have hx : (Graph.identity line).Represents (fun j => X j) := by
    intro j
    rw [Graph.pull_identity, AlgHom.id_apply]
  rw [Graph.represents_iff_sub_mem _ hx]
  exact forall_congr' fun j => (Ideal.mem_bot :
    p j - X j ∈ (⊥ : Ideal (MvPolynomial (Fin 1) ℤ)) ↔ _).trans sub_eq_zero

/-- The identity and zero tuples already give opposite representative tests. -/
theorem representative_test :
    (Graph.identity line).Represents (fun j => X j) ∧
    ¬ (Graph.identity line).Represents (fun _ => 0) := by
  rw [representative_iff, representative_iff]
  exact ⟨fun _ => rfl, fun h => X_ne_zero (0 : Fin 1) (h 0).symm⟩

/-- On the entire line degree one suffices and degree zero fails, even
when the test allows an arbitrary choice of representative. -/
theorem degree_test :
    (Graph.identity line).HasBound 1 ∧ ¬ (Graph.identity line).HasBound 0 := by
  refine ⟨⟨_, representative_test.1, fun j => (totalDegree_X j).le⟩, ?_⟩
  rintro ⟨p, h, hd⟩
  have hz := hd 0
  rw [(representative_iff p).mp h, totalDegree_X] at hz
  exact Nat.not_succ_le_zero _ hz

/-- Retaining the identity on all solutions forces agreement with the
ambient identity, so a zero operation cannot take its place. -/
theorem factor_test :
    (Graph.identity line).Factors (Polynomial.Graph.readPolynomial (fun j => X j)) ∧
    ¬ (Graph.identity line).Factors (Polynomial.Graph.readPolynomial (fun _ => 0)) := by
  simp only [Graph.factors_iff, Polynomial.Graph.polynomial_readPolynomial]
  exact representative_test

/-- A complete ambient record cannot pair the identity restriction with the
zero ambient operation. Both choices of operation are tested at the same rank. -/
theorem ambient_test :
    (∃ A : Ambient line line, A.restricted = Graph.identity line ∧
      A.operation = Polynomial.Graph.readPolynomial (fun j => X j)) ∧
    ¬ ∃ A : Ambient line line, A.restricted = Graph.identity line ∧
      A.operation = Polynomial.Graph.readPolynomial (fun _ => 0) := by
  refine ⟨⟨⟨_, _, factor_test.1⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨A, hr, ha⟩
  have h := A.factor
  rw [hr, ha] at h
  exact factor_test.2 h

/-- The constant zero map as a linear graph on the lifted coordinate. -/
def zeroLinear : LinearGraph ℤ (ULift (Fin 1)) (ULift (Fin 1)) :=
  LinearGraph.read
    { app := fun _ _ _ => 0
      naturality := fun f _ _ => map_zero f }

/-- For a comparison into the origin only the value of the image at the
generic coordinate needs to be tested. -/
theorem admissible_iff (F : LinearGraph ℤ (ULift (Fin 1)) (ULift (Fin 1))) :
    LinearAmbient.Admissible line origin (LinearGraph.matrices.symm F) ↔
      F.graph.app line.Coord (fun i => line.universal.val i.down) ⟨0⟩ = 0 := by
  rw [LinearAmbient.admissible_iff_generic,
    origin.holds_singleton (X 0) rfl, aeval_X]
  have h := congrFun (unlift_app F (CommAlgCat.of ℤ line.Coord) line.universal.val) 0
  exact iff_of_eq (congrArg (fun a : line.Coord => a = 0) h)

/-- The zero matrix sends the integral line to the origin. The matrix
extracted from the identity graph fails the same equation. -/
theorem matrix_test :
    LinearAmbient.Admissible line origin (LinearGraph.matrices.symm zeroLinear) ∧
    ¬ LinearAmbient.Admissible line origin
      (LinearGraph.matrices.symm (LinearGraph.identity ℤ (ULift (Fin 1)))) := by
  rw [admissible_iff, admissible_iff]
  constructor
  · rw [zeroLinear, LinearGraph.app_read]
    rfl
  · rw [LinearGraph.identity_graph, Polynomial.Graph.app_identity]
    change ¬ line.classOf (X 0) = 0
    rw [Presentation.classOf_eq_zero]
    exact fun h => X_ne_zero _ (Ideal.mem_bot.mp h)

/-- A prescribed ambient linear graph occurs precisely when its own
matrix passes the universal solution test. -/
theorem linear_record_iff (F : LinearGraph ℤ (ULift (Fin 1)) (ULift (Fin 1))) :
    (∃ W : LinearAmbient line origin, W.linear = F) ↔
      LinearAmbient.Admissible line origin (LinearGraph.matrices.symm F) := by
  rw [← LinearAmbient.unique_record_iff]
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨W, rfl, fun _ h => LinearAmbient.ext h⟩
  · exact ExistsUnique.exists

/-- The two matrix outcomes remain distinct for the full comparison record. -/
theorem linear_record_test :
    (∃ W : LinearAmbient line origin, W.linear = zeroLinear) ∧
    ¬ ∃ W : LinearAmbient line origin, W.linear = LinearGraph.identity ℤ (ULift (Fin 1)) := by
  rw [linear_record_iff, linear_record_iff]
  exact matrix_test

/-- The identity matrix does not carry the integral line into the solution
set of twice the variable. After reduction modulo two, the very same
matrix, mapped entry by entry, becomes admissible. -/
theorem matrix_change_not_reflected :
    let F := LinearGraph.identity ℤ (ULift (Fin 1))
    let M := LinearGraph.matrices.symm F
    let φ := algebraMap ℤ (ZMod 2)
    ¬ LinearAmbient.Admissible line Presentation.twice M ∧
      LinearAmbient.Admissible (line.change φ) (Presentation.twice.change φ) (M.map φ) := by
  intro F M φ
  constructor
  · intro h
    let one : line.Point ℤ :=
      ⟨fun _ => 1, (line.holds_iff _).mpr bot_le⟩
    have he := (LinearAmbient.admissible_iff_points line Presentation.twice F).mp h
      (CommAlgCat.of ℤ ℤ) one
    rw [unlift_app] at he
    simp only [F, LinearGraph.identity_graph, Polynomial.Graph.app_identity] at he
    exact Presentation.twice_membership.1 he
  · have h := LinearAmbient.admissible_iff_generic (line.change φ)
      (Presentation.twice.change φ) (LinearGraph.matrices (M.map φ))
    rw [Equiv.symm_apply_apply, Presentation.holds_iff, twice_change] at h
    exact h.mpr bot_le

/-- Zero is an integral solution of the torsion equation. -/
def integralZero : Presentation.twice.Point ℤ :=
  ⟨0, by
    rw [Presentation.holds_singleton _ (2 * X 0) rfl]
    simp only [map_mul, aeval_X, Pi.zero_apply, mul_zero]⟩

/-- Reduction makes the tuple one into a genuine solution. Even so,
a natural endomorphism fixing the integral zero cannot carry its
reduction to this new solution. -/
theorem naturality_test :
    let P := Presentation.twice
    let f := Algebra.ofId ℤ (ZMod 2)
    let y := P.push f integralZero
    (∃ G : Graph P P, G.app ℤ integralZero = integralZero ∧ G.app (ZMod 2) y = y) ∧
    ¬ ∃ G : Graph P P, G.app ℤ integralZero = integralZero ∧
      G.app (ZMod 2) y = ⟨f ∘ (fun _ => 1), Presentation.twice_membership.2⟩ := by
  intro P f y
  refine ⟨⟨Graph.identity P, Graph.app_identity ℤ integralZero,
    Graph.app_identity (ZMod 2) y⟩, ?_⟩
  rintro ⟨G, hz, hy⟩
  have e : P.push f (G.app ℤ integralZero) = G.app (ZMod 2) y :=
    G.naturality (A := CommAlgCat.of ℤ ℤ) (B := CommAlgCat.of ℤ (ZMod 2)) f integralZero
  rw [hz, hy] at e
  have h : f 0 = f 1 := congrArg (fun x : P.Point (ZMod 2) => x.val (0 : Fin 1)) e
  rw [map_zero, map_one] at h
  exact zero_ne_one h

/-- The singleton value at the integer tuple one is forced by the equation
`2x = 0`. The positive membership after reduction is proved in `twice_tables`. -/
theorem domain_test :
    (∃ D : Domain ℤ, D.presentation = Presentation.twice ∧
      ¬ D.membership.value ⟨CommAlgCat.of ℤ ℤ, fun _ => 1⟩) ∧
    ¬ ∃ D : Domain ℤ, D.presentation = Presentation.twice ∧
      D.membership.value ⟨CommAlgCat.of ℤ ℤ, fun _ => 1⟩ := by
  refine ⟨⟨Domain.read _, rfl, twice_tables.1⟩, ?_⟩
  rintro ⟨D, hp, h⟩
  have he := (D.exactness (CommAlgCat.of ℤ ℤ) _).mp h
  rw [hp] at he
  exact Presentation.twice_membership.1 he

end

end SHIGURE.Reconstruction.Equation.Witnesses
