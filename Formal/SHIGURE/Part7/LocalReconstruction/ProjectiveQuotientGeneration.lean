import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientBoundChange

/-! # Generation of the two degree filtrations on free charts

## Implementation notes

The changed module can acquire a basis even when the original module has
no basis. Each new linear form is a linear combination of extended forms.
Multiplication by one such form raises the available degree by one. Hence
a monomial in a local frame is a combination of global polynomials of the
same degree bound. Passing to the image in the quotient gives generation
of classes without requiring any agreement between local representatives.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation.Presentation

open MvPolynomial SymmetricAlgebra

noncomputable section

variable {R : Type u} [CommRing R] (P : Presentation R) (S : Type u)
  [CommRing S] [Algebra R S] {d e : ℕ}

/-- The scalar span of the original bounded functions after extension. -/
private def generated (d : ℕ) : Submodule S (Sym S (P.extension S)) :=
  Submodule.span S (P.extendSym S '' (P.bounded d : Set (Sym R P.ambient)))

/-- Increasing the bound can only enlarge this span. -/
private theorem generated_mono (h : d ≤ e) :
    P.generated S d ≤ P.generated S e := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro p hp T _ _ n a ha
  exact (hp T n a ha).trans h

/-- Multiplication by an original linear form uses at most one more degree. -/
private theorem bounded_mul {p : Sym R P.ambient} (h : p ∈ P.bounded d)
    (l : Module.Dual R P.ambient) : p * ι R _ l ∈ P.bounded (d + 1) := by
  intro T _ _ n a ha
  rw [map_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (h T n a ha) (ha l))

/-- After extension even a new linear form can be used, because the changed
dual is spanned by the original dual under extension of scalars. -/
private theorem generated_mul {p : Sym S (P.extension S)} (h : p ∈ P.generated S d) :
    ∀ l : Module.Dual S (P.extension S), p * ι S _ l ∈ P.generated S (d + 1) := by
  apply extend_test S (P := P) ((LinearMap.mulLeft S p).comp (ι S _))
    (P.generated S (d + 1))
  intro l
  change p * ι S _ (P.extendForm S l) ∈ P.generated S (d + 1)
  rw [← P.extendSym_ι]
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨q, hq, rfl⟩ := hp
    rw [← map_mul]
    exact Submodule.subset_span ⟨_, P.bounded_mul hq l, rfl⟩
  | zero => rw [zero_mul]; exact (P.generated S _).zero_mem
  | add p q _ _ hp hq => rw [add_mul]; exact (P.generated S _).add_mem hp hq
  | smul a p _ hp => rw [smul_mul_assoc]; exact (P.generated S _).smul_mem a hp

/-- Iterating the one-form step handles an arbitrary exponent. -/
private theorem generated_mul_pow {p : Sym S (P.extension S)} (h : p ∈ P.generated S d)
    (l : Module.Dual S (P.extension S)) (n : ℕ) :
    p * ι S _ l ^ n ∈ P.generated S (d + n) := by
  induction n with
  | zero => simpa only [pow_zero, mul_one, Nat.add_zero] using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact P.generated_mul S ih l

variable (B : Frame (P.change S))

/-- Each local monomial belongs to the span at the sum of its exponents. -/
private theorem monomial_mem (w : Fin B.rank →₀ ℕ) (a : S) :
    B.ambient.symm (monomial w a) ∈ P.generated S (w.sum fun _ m => m) := by
  induction w using Finsupp.induction₂ with
  | zero =>
    have h : (1 : Sym R P.ambient) ∈ P.bounded 0 := by
      intro T _ _ n k _
      rw [map_one, totalDegree_one]
    rw [← C_apply, ← algebraMap_eq, AlgEquiv.commutes, Finsupp.sum_zero_index,
      Algebra.algebraMap_eq_smul_one]
    exact (P.generated S 0).smul_mem a (Submodule.subset_span ⟨1, h, map_one _⟩)
  | add_single i n w _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl), monomial_add_single, map_mul, map_pow,
      ← B.ambient_basis, AlgEquiv.symm_apply_apply]
    exact P.generated_mul_pow S ih _ n

include B in
/-- Degree on a free chart is the span of the scalar extensions of all
global polynomials of that degree bound. A basis on the original module
is unnecessary, and the coefficient map need not be flat. -/
theorem bounded_eq_span (d : ℕ) :
    (P.change S).bounded d =
      Submodule.span S (P.extendSym S '' (P.bounded d : Set (Sym R P.ambient))) := by
  change (P.change S).bounded d = P.generated S d
  apply le_antisymm
  · intro p hp
    have h := (B.bounded_iff p d).mp hp
    let q := B.ambient p
    have hq : B.ambient.symm q ∈ P.generated S d := by
      rw [q.as_sum, map_sum]
      apply Submodule.sum_mem
      intro w hw
      exact P.generated_mono S ((le_totalDegree hw).trans h) (P.monomial_mem S B w _)
    simpa only [q, AlgEquiv.symm_apply_apply] using hq
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact extend_bounded S hp

include B in
/-- For bounded classes, take the image before extending. No lifts are
chosen compatibly on different charts. -/
theorem classes_eq_span (d : ℕ) :
    (P.change S).classes d =
      Submodule.span S (P.mapCoord S '' (P.classes d : Set P.Coord)) := by
  change ((P.change S).bounded d).map (P.change S).classOf.toLinearMap = _
  rw [P.bounded_eq_span S B, Submodule.map_span, Set.image_image]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨P.classOf q, ⟨q, hq, rfl⟩, P.mapCoord_classOf S q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, (P.mapCoord_classOf S q).symm⟩

end

end SHIGURE.Reconstruction.ProjectiveEquation.Presentation
