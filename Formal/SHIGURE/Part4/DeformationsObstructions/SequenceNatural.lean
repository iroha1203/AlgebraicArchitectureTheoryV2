import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceData

/-! # Restriction of the chosen input, all solutions, and homogeneous translations -/

noncomputable section
namespace SHIGURE.Alternating
open CategoryTheory SemanticChanges.AffineProtocol
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]


/-- Explicit even entries of the prescribed input. -/
theorem even (n : ℕ) : input R (2*n) = 1 := if_pos (by omega)

/-- Explicit odd entries of the prescribed input. -/
theorem odd (n : ℕ) : input R (2*n+1) = 0 := if_neg (by omega)

/-- Every stage uses the original recurrence. -/
theorem diff_apply (c : ℕ → R) (n : ℕ) : diff R c n = c n - 2 * c (n+1) := rfl

/-- Preserve the very same inhomogeneous term under change of coefficients. -/
theorem map_input (f : R →+* S) (n : ℕ) : f (input R n) = input S n := by
  simp only [input]
  split <;> simp

/-- The recurrence commutes with the coefficient map on all sequences. -/
theorem map_diff (f : R →+* S) (c : ℕ → R) (n : ℕ) :
    diff S (fun k => f (c k)) n = f (diff R c n) := by
  rw [diff_apply,diff_apply,map_sub,map_mul,map_ofNat]

/-- Apply the coefficient map to an actual protocol solution. -/
def restrict (f : R →+* S) (x : Lifts R) : Lifts S := by
  refine ⟨fun k => f (x.val k),(solution _).mpr ?_⟩
  funext n
  rw [map_diff,(solution _).mp x.property,map_input]

/-- Restricting translations gives a homomorphism on the homogeneous part. -/
def linear (f : R →+* S) : Group R →+ Group S where
  toFun g := ⟨fun k => f (g.val k),by
    have h : diff R g.val = 0 := g.property
    apply AddMonoidHom.mem_ker.mpr
    funext n
    rw [map_diff,h,Pi.zero_apply,map_zero,Pi.zero_apply]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_add' x y := Subtype.ext (funext fun n => map_add f (x.val n) (y.val n))

end SHIGURE.Alternating
