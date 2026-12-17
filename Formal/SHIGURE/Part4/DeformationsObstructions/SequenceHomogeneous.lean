import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNatural

/-! # Repeated doubling of homogeneous solutions of (13.4) -/

noncomputable section
namespace SHIGURE.Alternating


variable {R : Type*} [CommRing R]

/-- The homogeneous law at an arbitrary stage. -/
theorem twice (g : Group R) (n : ℕ) : g.val n = 2 * g.val (n+1) := by
  have h : diff R g.val = 0 := g.property
  exact sub_eq_zero.mp (congrFun h n)

/-- All powers of two divide every stage in the coefficient ring. -/
theorem power (g : Group R) (n k : ℕ) :
    g.val n = 2^k * g.val (n+k) := by
  induction k with
  | zero => rw [pow_zero,one_mul,Nat.add_zero]
  | succ k ih => exact ih.trans (by rw [twice g (n+k),pow_succ,mul_assoc,Nat.add_assoc])

/-- Read the first entry as a homomorphism of abelian groups. -/
def initialMap (R : Type*) [CommRing R] : Group R →+ R where
  toFun g := g.val 0
  map_zero' := rfl
  map_add' _ _ := rfl

end SHIGURE.Alternating
