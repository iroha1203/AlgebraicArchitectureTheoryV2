import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientChange
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCharts
import Formal.SHIGURE.Part2.Descent.FiniteLocallyFree
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Simultaneous free charts for projective equation carriers

## Implementation notes

The finite principal cover of Part 2 is applied separately to each original
ambient module. Around a prime we multiply the finitely many chosen
coefficients. Triviality persists on this smaller principal open by the
tensor comparison for successive scalar extensions. A finite subcover
then supplies the frames, with no constant-rank hypothesis.
-/

universe u v

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CoefficientDescent
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R]

namespace Presentation

/-- Freeness on the actual changed ambient module near any prime. -/
theorem free_near (P : Presentation R) (p : PrimeSpectrum R) :
    ∃ f : R, f ∉ p.asIdeal ∧ Module.Free (Localization.Away f)
      (Localization.Away f ⊗[R] P.ambient) := by
  have h : FiniteLocallyFree R P.ambient :=
    finiteLocallyFree_iff_finite_projective.mpr ⟨P.finite, P.projective⟩
  obtain ⟨s, hs, hl⟩ := h
  have outside : ∃ f : s, f.val ∉ p.asIdeal := by
    by_contra! h
    have e : Ideal.span (s : Set R) ≤ p.asIdeal :=
      Ideal.span_le.mpr fun x hx => h ⟨x, hx⟩
    rw [hs] at e
    exact p.isPrime.ne_top (top_unique e)
  obtain ⟨f, hf⟩ := outside
  letI := (hl f).1
  exact ⟨f.val, hf, Module.Free.of_equiv
    (LocalizedModule.equivTensorProduct (Submonoid.powers f.val) P.ambient)⟩

/-- Trivializations persist on smaller principal opens. -/
theorem free_refine (P : Presentation R) {f g : R} (h : f ∣ g)
    (hf : Module.Free (Localization.Away f) (Localization.Away f ⊗[R] P.ambient)) :
    Module.Free (Localization.Away g) (Localization.Away g ⊗[R] P.ambient) := by
  let S := Localization.Away f
  let T := Localization.Away g
  have u : IsUnit (algebraMap R T f) := IsLocalization.Away.isUnit_of_dvd g h
  let φ : S →+* T := IsLocalization.Away.lift f u
  letI : Algebra S T := φ.toAlgebra
  letI : IsScalarTower R S T :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq f u r).symm
  exact Module.Free.of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P.ambient)

/-- A free neighborhood at a specified prime has a finite basis, including
rank zero. Empty principal opens are never needed in the construction. -/
theorem frame_near (P : Presentation R) (p : PrimeSpectrum R) {f : R}
    (hf : f ∉ p.asIdeal)
    (h : Module.Free (Localization.Away f) (Localization.Away f ⊗[R] P.ambient)) :
    Nonempty (Frame (P.change (Localization.Away f))) := by
  let S := Localization.Away f
  have hu : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_away_comap_range S f]
    exact hf
  obtain ⟨q, _⟩ := hu
  letI := q.nontrivial
  exact ⟨⟨Module.finrank S (S ⊗[R] P.ambient), Module.finBasis S (S ⊗[R] P.ambient)⟩⟩

end Presentation

/-- Every finite family admits one finite simultaneous free cover. It can be
empty over the zero ring. The conclusion also applies to all sorts of a
finite diagram at once. -/
theorem simultaneous {ι : Type v} [Finite ι] (P : ι → Presentation R) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ f : s, ∀ i, Nonempty (Frame ((P i).change (Localization.Away f.val))) := by
  classical
  letI := Fintype.ofFinite ι
  let good : Set R := {f | ∀ i, Nonempty (Frame ((P i).change (Localization.Away f)))}
  have spans : Ideal.span good = ⊤ := by
    by_contra proper
    obtain ⟨I, hI, hs⟩ := Ideal.exists_le_maximal _ proper
    let p : PrimeSpectrum R := ⟨I, hI.isPrime⟩
    choose f outside free using fun i => (P i).free_near p
    let g := ∏ i, f i
    have hg : g ∉ p.asIdeal := by
      exact p.asIdeal.primeCompl.prod_mem (fun i _ => outside i)
    have hgood : g ∈ good := by
      intro i
      exact (P i).frame_near p hg
        ((P i).free_refine (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) (free i))
    exact hg (hs (Ideal.subset_span hgood))
  obtain ⟨s, keep, hs⟩ := (Ideal.span_eq_top_iff_finite good).mp spans
  exact ⟨s, hs, fun f => keep f.property⟩

/-- A cover of the base with a frame for each side of an equation graph. -/
structure Cover (P Q : Presentation R) where
  /-- Principal opens are indexed by their base coefficients. -/
  opens : Finset R
  /-- The opens cover the whole coefficient spectrum. -/
  spans : Ideal.span (opens : Set R) = ⊤
  /-- Input frame on each member of the cover. -/
  input (f : opens) : Frame (P.change (Localization.Away f.val))
  /-- Output frame, possibly of a different rank even on the same open. -/
  output (f : opens) : Frame (Q.change (Localization.Away f.val))

/-- The local frame hypothesis is available for every pair of presentations. -/
theorem Cover.exists (P Q : Presentation R) : Nonempty (Cover P Q) := by
  obtain ⟨s, hs, h⟩ := simultaneous (fun i : Bool => if i then P else Q)
  exact ⟨⟨s, hs, fun f => (h f true).some, fun f => (h f false).some⟩⟩

end

end SHIGURE.Reconstruction.ProjectiveEquation
