import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Supplement
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Witness
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Certificate

/-! # Enlarging a matrix publication and retaining witnesses

Proposition 20.26, the monotonicity and impossibility arguments.

## Implementation notes

A counterexample after selection is already a counterexample to the
initial publication. Its unchanged coordinates also witness that every
selected reading leaves it unresolved. The conversion in either direction
moves only the evidence, and preserves the actual local pair or family.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

universe r i d j
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d} {J : Type j}
variable {D : Data R I E} (M : Menu D J)
variable [DecidableEq I] [Fintype E] [LinearOrder E]
variable [Fintype J] [LinearOrder J]

/-- Sufficient matrix publications remain sufficient after adding readings. -/
theorem good_mono : Monotone M.Good :=
  fun s t h hs => (M.good_iff_sufficient t).mpr
    (M.toMenu.sufficient_mono D.e _ h ((M.good_iff_sufficient s).mp hs))

/-- The full matrix test detects existence of any public completion. -/
theorem exists_iff_univ : (∃ s, M.Good s) ↔ M.Good Finset.univ :=
  ⟨fun ⟨s, hs⟩ => M.good_mono (Finset.subset_univ s) hs, fun h => ⟨_, h⟩⟩

variable (s : Finset J)

/-- The original pair or tuple remains a failure for the initial
readings, with no separator in the selected set. -/
def residualOfFailure (b : D.Failure (M.localMatrix s) (M.sharedMatrix s)) :
    M.toMenu.Residual D.e (fun _ => {0}) s :=
  match b with
  | .inl p =>
    let p₀ : M.toMenu.BadPair D.e :=
      ⟨p.1, ⟨p.2.val, ((M.local_eq_iff s _ _ _).mp p.2.property.1).1, p.2.property.2⟩⟩
    ⟨.inl p₀, (M.toMenu.pair_remains_iff (ok := fun _ => {0}) s p₀).mp
      ((M.local_iff_product s _ _ _).mp p.2.property.1)⟩
  | .inr x =>
    have hx : x.val ∈ D.shared.published D.F (M.toMenu.u s) :=
      (M.published_eq_product s) ▸ x.property.1
    let x₀ : M.toMenu.BadFamily D.e (fun _ => {0}) :=
      ⟨x.val, fun d => ((M.toMenu.u_eq_iff s d _ _).mp (hx d)).1, x.property.2⟩
    ⟨.inr x₀, (M.toMenu.family_remains_iff s x₀).mp hx⟩

/-- Reinterpret any unseparated initial failure at the selected matrices. -/
def failureOfResidual (b : M.toMenu.Residual D.e (fun _ => {0}) s) :
    D.Failure (M.localMatrix s) (M.sharedMatrix s) :=
  match b with
  | ⟨.inl p, h⟩ =>
    .inl ⟨p.1, ⟨p.2.val, (M.local_iff_product s _ _ _).mpr
      ((M.toMenu.pair_remains_iff (ok := fun _ => {0}) s p).mpr h), p.2.property.2⟩⟩
  | ⟨.inr x, h⟩ =>
    .inr ⟨x.val, (M.published_eq_product s).symm ▸ (M.toMenu.family_remains_iff s x).mpr h,
      x.property.2⟩

/-- Converting the solver's failure to an initial witness and back gives
the very same counterexample. -/
theorem failure_restored (b : D.Failure (M.localMatrix s) (M.sharedMatrix s)) :
    M.failureOfResidual s (M.residualOfFailure s b) = b := by
  cases b <;> rfl

end SHIGURE.LocalVisibility.Affine.Menu
