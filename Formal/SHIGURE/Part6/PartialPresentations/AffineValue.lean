import Formal.SHIGURE.Part6.PartialPresentations.Supervaluation
import Formal.SHIGURE.Part6.PartialPresentations.AffineCompletion

/-! # Affine supervaluation (Proposition 18.9)

## Implementation notes

The finite test takes a point and generators of the coordinate image. This
lets it evaluate equations after another presentation has already computed
that image, as in Proposition 19.12. The residual existential uses the
finite divisibility and zero-row checks of `Smith.Form.decideImage`.
Enumerating completions would exclude infinite lattices. The image description
supplies a completion at parameter zero, so the test returns a truth
value directly. Redundant generators give the same universal and existential
tests and allow the use of the integral directions from Lemma 21.24 without
choosing a basis.
-/

namespace SHIGURE.Observation

open Smith Matrix
universe u v
variable {R : Type v} [CommRing R] {m n k q : ℕ}

section Parameters

variable (x₀ : Fin n → R) (K : Mat R n k) (B : Mat R q n) (e : Fin q → R)

/-- Proposition 18.9, universal parameter test. The zero parameter determines
the constant term and equality of all matrix actions determines the matrix. -/
theorem forall_affine_iff :
    (∀ t, B *ᵥ (x₀ + K *ᵥ t) = e) ↔ B *ᵥ x₀ = e ∧ B * K = 0 := by
  constructor
  · intro h
    have h₀ : B *ᵥ x₀ = e := by simpa using h 0
    refine ⟨h₀, Matrix.ext_iff_mulVec.mpr fun t => ?_⟩
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, h₀, add_eq_left,
      Matrix.zero_mulVec] using h t
  · rintro ⟨h₀, hK⟩ t
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec, add_zero, h₀]

/-- Proposition 18.9, existential parameter test by the substitution of Lemma 21.24. -/
theorem exists_affine_iff :
    (∃ t, B *ᵥ (x₀ + K *ᵥ t) = e) ↔ ∃ t, (B * K) *ᵥ t = e - B *ᵥ x₀ :=
  exists_congr fun t => ((Smith.System.mk x₀ K B e).parameter_iff t).symm

variable {W : Type u} (coord : W → Fin n → R) {C : Set W}
  (h : ∀ x, (∃ y ∈ C, coord y = x) ↔ ∃ t, x = x₀ + K *ᵥ t)

include h

/-- Transfer the universal test of Proposition 18.9 along the full coordinate
image of the completion family, allowing multiple completions at each point. -/
theorem forall_affine_coord_iff :
    (∀ y ∈ C, B *ᵥ coord y = e) ↔ B *ᵥ x₀ = e ∧ B * K = 0 := by
  rw [← forall_affine_iff]
  constructor
  · intro ha t
    obtain ⟨y, hy, he⟩ := (h _).mpr ⟨t, rfl⟩
    rw [← he, ha y hy]
  · intro ha y hy
    obtain ⟨t, he⟩ := (h _).mp ⟨y, hy, rfl⟩
    rw [he, ha t]

/-- Transfer solvability in Proposition 18.9 back to an actual member of the
completion family using the reverse inclusion in the image description. -/
theorem exists_affine_coord_iff :
    (∃ y ∈ C, B *ᵥ coord y = e) ↔ ∃ t, (B * K) *ᵥ t = e - B *ᵥ x₀ := by
  rw [← exists_affine_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨t, ht⟩ := (h _).mp ⟨y, hy, rfl⟩
    exact ⟨t, ht ▸ he⟩
  · rintro ⟨t, ht⟩
    obtain ⟨y, hy, he⟩ := (h _).mpr ⟨t, rfl⟩
    exact ⟨y, hy, by rw [he, ht]⟩

end Parameters

variable [IsDomain R] [DecidableEq R]

section Decision

variable (D : Strategy R) (x₀ : Fin n → R) (K : Mat R n k) (B : Mat R q n) (e : Fin q → R)

/-- Finite test of Proposition 18.9. After the constant and direction checks,
the supplied elimination algorithm decides the residual image membership. -/
def affineTruth : Truth :=
  letI : Decidable (B * K = 0) := decidable_of_iff _ Matrix.ext_iff
  letI : Decidable (B *ᵥ x₀ = e) := decidable_of_iff _ funext_iff.symm
  if B *ᵥ x₀ = e ∧ B * K = 0 then .yes
  else
    letI := (D.reduce (B * K)).decideImage (e - B *ᵥ x₀)
    if ∃ t, (B * K) *ᵥ t = e - B *ᵥ x₀ then .unknown else .no

/-- The affirmative branch of the finite test in Proposition 18.9. -/
theorem affineTruth_yes_iff :
    affineTruth D x₀ K B e = .yes ↔ B *ᵥ x₀ = e ∧ B * K = 0 := by
  dsimp only [affineTruth]
  split_ifs <;> simp_all

/-- The negative branch of Proposition 18.9. In the affirmative case,
the base point already witnesses solvability of the residual equation. -/
theorem affineTruth_no_iff :
    affineTruth D x₀ K B e = .no ↔ ¬ ∃ t, (B * K) *ᵥ t = e - B *ᵥ x₀ := by
  dsimp only [affineTruth]
  split
  next h =>
    exact iff_of_false (by decide) fun hn => hn ⟨0, by rw [Matrix.mulVec_zero, h.1, sub_self]⟩
  next => split_ifs <;> simp_all

/-- The mixed branch of Proposition 18.9 requires a solution and failure
of the universal test. -/
theorem affineTruth_unknown_iff :
    affineTruth D x₀ K B e = .unknown ↔
      (∃ t, (B * K) *ᵥ t = e - B *ᵥ x₀) ∧ ¬ (B *ᵥ x₀ = e ∧ B * K = 0) := by
  dsimp only [affineTruth]
  split_ifs <;> simp_all

/-- Proposition 18.9 for any parametrization of the full coordinate image.
The zero parameter provides the nonemptiness required by Definition 18.4. -/
theorem value_eq_affineTruth {W : Type u} (coord : W → Fin n → R) {C : Set W}
    (h : ∀ x, (∃ y ∈ C, coord y = x) ↔ ∃ t, x = x₀ + K *ᵥ t) :
    value C (fun y => B *ᵥ coord y = e) = some (affineTruth D x₀ K B e) := by
  obtain ⟨y, hy, _⟩ := (h _).mpr ⟨0, rfl⟩
  have hc : C.Nonempty := ⟨y, hy⟩
  have ha := forall_affine_coord_iff x₀ K B e coord h
  have he := exists_affine_coord_iff x₀ K B e coord h
  cases ht : affineTruth D x₀ K B e with
  | yes => exact (value_yes hc _).mpr (ha.mpr ((affineTruth_yes_iff ..).mp ht))
  | no =>
    have hn := (affineTruth_no_iff ..).mp ht
    exact (value_no hc _).mpr fun z hz e' => hn (he.mp ⟨z, hz, e'⟩)
  | unknown =>
    obtain ⟨hs, hn⟩ := (affineTruth_unknown_iff ..).mp ht
    refine (value_unknown hc _).mpr ⟨he.mpr hs, ?_⟩
    obtain ⟨z, hz, hf⟩ := not_forall₂.mp (mt ha.mp hn)
    exact ⟨z, hz, hf⟩

end Decision

namespace Affine

variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F}
  {S : Smith.System R m n k} (a : Affine P S) (D : Strategy R)
  {w} (hw : w ∈ P.Comp) (B : Mat R q n) (e : Fin q → R)

include hw

/-- Proposition 18.9 on the completions of Theorem 18.3, with generators
computed by Lemma 21.24 and the prescribed completion as base point. -/
theorem value_eq_affineTruth :
    value P.Comp (fun y => B *ᵥ a.coord y = e) =
      some (affineTruth D (a.coord w) (S.directions D) B e) :=
  Observation.value_eq_affineTruth D _ _ B e a.coord (a.all_coordinates D hw)

/-- Proposition 18.9, definite truth on the original completion family. -/
theorem value_yes_iff :
    value P.Comp (fun y => B *ᵥ a.coord y = e) = some .yes ↔
      B *ᵥ a.coord w = e ∧ B * S.directions D = 0 := by
  rw [a.value_eq_affineTruth D hw B e, Option.some.injEq, affineTruth_yes_iff]

/-- Proposition 18.9, definite refutation on the original completion family. -/
theorem value_no_iff :
    value P.Comp (fun y => B *ᵥ a.coord y = e) = some .no ↔
      ¬ ∃ t, (B * S.directions D) *ᵥ t = e - B *ᵥ a.coord w := by
  rw [a.value_eq_affineTruth D hw B e, Option.some.injEq, affineTruth_no_iff]

/-- Proposition 18.9, uncertainty on the original completion family. -/
theorem value_unknown_iff :
    value P.Comp (fun y => B *ᵥ a.coord y = e) = some .unknown ↔
      (∃ t, (B * S.directions D) *ᵥ t = e - B *ᵥ a.coord w) ∧
      ¬ (B *ᵥ a.coord w = e ∧ B * S.directions D = 0) := by
  rw [a.value_eq_affineTruth D hw B e, Option.some.injEq, affineTruth_unknown_iff]

end Affine
end SHIGURE.Observation
