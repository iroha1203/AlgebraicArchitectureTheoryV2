import Formal.SHIGURE.Part4.DeformationsObstructions.FutureFourth

/-! # All fourth-order representatives in Example 12.22 -/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open Jet
variable (k : Type u) [CommRing k]

/-- Polynomial representative with the prescribed first-order direction. -/
def series (a b : k) : RingAt k 4 :=
  eps k 4 + algebraMap k _ a * eps k 4 ^ 2 + algebraMap k _ b * eps k 4 ^ 3

/-- The complete fiber, including all choices at the intermediate stage. -/
theorem fiber (x : RingAt k 4) :
    reduce k (lower k x) = eps k 2 ↔ ∃ a b : k, x = series k a b := by
  rw [Jet.lift_iff]
  apply exists_congr
  intro a
  let y := eps k 4 + algebraMap k (RingAt k 4) a * eps k 4 ^ 2
  have e : lower k y = eps k 3 + algebraMap k _ a * eps k 3 ^ 2 := by
    unfold y
    rw [map_add, map_mul, map_pow, lower_eps, AlgHom.commutes]
  rw [← e, ← sub_eq_zero, ← map_sub, lower_zero]
  exact exists_congr fun b => by rw [sub_eq_iff_eq_add, add_comm]; rfl

/-- Higher terms make no contribution to the cube in this quotient. -/
theorem series_cube (a b : k) : series k a b ^ 3 = eps k 4 ^ 3 := by
  let z := algebraMap k (RingAt k 4) a + algebraMap k _ b * eps k 4
  have e : series k a b = eps k 4 * (1 + z * eps k 4) := by
    unfold series z
    ring
  rw [e,mul_pow]
  linear_combination (3 * z + 3 * z ^ 2 * eps k 4 + z ^ 3 * eps k 4 ^ 2) * eps_pow k 4

end SHIGURE.Future
