import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-!
# The correction cokernel in Proposition 13.7

## Implementation notes

The correction differential has the opposite sign to the shift difference.
Negating the input identifies their images and leaves the residual class
unchanged. We compare the additive quotients since the coordinate maps
need not respect the original scalar action.
-/

noncomputable section

namespace SHIGURE.Universal

open CountableTower

universe u v w
variable {R : Type u} [CommRing R] {U : Type v} {V : Type w}
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  (d : U →ₗ[R] V) (e : U ≃+ (ℕ → ℤ)) (f : V ≃+ (ℕ → ℤ))
  (h : ∀ x, f (d x) = -shiftDifference (M := fun _ => ℤ) (doubling ℤ) (e x))

/-- Identify the correction cokernel of Proposition 13.7 with the first
derived limit of the integral doubling tower in (13.6). -/
def signedQuotient :
    (V ⧸ LinearMap.range d) ≃+ LimOne (M := fun _ => ℤ) (doubling ℤ) := by
  let D := shiftDifference (M := fun _ => ℤ) (doubling ℤ)
  refine QuotientAddGroup.congr (LinearMap.range d).toAddSubgroup
    (LinearMap.range D).toAddSubgroup f ?_
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨-e x, (map_neg D (e x)).trans (h x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := e.surjective (-y)
    refine ⟨d x, ⟨x, rfl⟩, ?_⟩
    change f (d x) = D y
    rw [h, hx, map_neg, neg_neg]

/-- The comparison sends a residual representative to its coordinates
with the sign of the prescribed request in Proposition 13.7. -/
theorem signedQuotient_apply (x : V) :
    signedQuotient d e f h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  rfl

end SHIGURE.Universal
