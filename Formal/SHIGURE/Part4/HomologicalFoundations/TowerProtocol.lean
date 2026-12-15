import Formal.SHIGURE.Part4.HomologicalFoundations.MittagLeffler
import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower
import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolHomEquivalence

/-!
# The shift equation in the native protocol (Examples 7.11 and 13.6)

The obstruction class lives in the cokernel over the original coefficient
ring. In particular all native arrows, including those presented without
any linearity assumption, are tested by the same equation.
-/

namespace SHIGURE.CountableTower

open CategoryTheory SemanticChanges.AffineProtocol

universe u

/-- The linear part of the protocol transition of Example 7.11. -/
def doubling (R : Type u) [CommRing R] : ∀ _ : ℕ, R →ₗ[R] R :=
  fun _ => 2 • LinearMap.id

/-- The transition acts by the coefficient of the state variable in (13.4). -/
@[simp] theorem doubling_apply {R : Type u} [CommRing R] (n : ℕ) (x : R) :
    doubling R n x = 2 * x := by
  simp [doubling, two_smul, two_mul]

/-- Example 13.6, recover a native change precisely when the shift class vanishes. -/
theorem protocol_nonempty_iff {R : Type u} [CommRing R] (a : ℕ → R) :
    Nonempty (fixedModel R (fun _ => 0) ⟶ fixedModel R a) ↔
    (Submodule.Quotient.mk a : LimOne (doubling R)) = 0 := by
  rw [class_eq_zero_iff]
  simp only [doubling_apply]
  constructor
  · rintro ⟨f⟩
    exact ⟨_, (zero_source_solution_iff a _).mp (protocolHomEquiv f).property⟩
  · rintro ⟨c, hc⟩
    exact ⟨protocolHomEquiv.symm ⟨c, (zero_source_solution_iff a c).mpr hc⟩⟩

/-- The zero request in Example 13.6 is realized by the identity. -/
theorem zero_class (R : Type u) [CommRing R] :
    (Submodule.Quotient.mk (fun _ => (0 : R)) : LimOne (doubling R)) = 0 :=
  (protocol_nonempty_iff _).mp ⟨𝟙 _⟩

/-- The alternating sequence of Example 12.8 and Proposition 13.7 for the protocol of Example 13.6. -/
def alternating (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 0

/-- Proposition 13.7, any integral solution would make a nonzero absolute
value strictly decrease at every second step, contradicting well-ordering. -/
theorem alternating_class_ne_zero :
    (Submodule.Quotient.mk alternating : LimOne (doubling ℤ)) ≠ 0 := by
  classical
  rw [ne_eq, class_eq_zero_iff]
  rintro ⟨x, hx⟩
  let P (t : ℕ) := ∃ n, (3 * x (2 * n) + 1).natAbs = t
  have hp : ∃ t, P t := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hp
  have h₀ := hx (2*n)
  have h₁ := hx (2*n+1)
  simp only [doubling_apply, alternating, if_pos (show 2*n % 2 = 0 by omega),
    if_neg (show ¬ (2*n+1) % 2 = 0 by omega)] at h₀ h₁
  have hmin := Nat.find_min' hp (show P (3 * x (2*(n+1)) + 1).natAbs from ⟨n+1, rfl⟩)
  rw [show 2*(n+1) = 2*n+1+1 by omega] at hmin
  omega

/-- Proposition 13.7, nonexistence in the original fixed-model category. -/
theorem no_alternating_arrow :
    ¬Nonempty (fixedModel ℤ (fun _ => 0) ⟶ fixedModel ℤ alternating) :=
  fun h => alternating_class_ne_zero ((protocol_nonempty_iff _).mp h)

/-- A constant tower with identity maps satisfies the image condition of C.4. -/
theorem identity_mittagLeffler :
    MittagLeffler (M := fun _ => ℤ) (fun _ => LinearMap.id (R := ℤ)) :=
  mittagLeffler_of_surjective _ (fun _ => Function.surjective_id)

/-- The same modules with protocol transitions fail the condition of C.4. -/
theorem doubling_not_mittagLeffler : ¬MittagLeffler (M := fun _ => ℤ) (doubling ℤ) := by
  intro h
  exact alternating_class_ne_zero ((limOne_subsingleton _ h).elim _ _)

end SHIGURE.CountableTower
