import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphs
import Formal.SHIGURE.Part2.Descent.FiniteLocallyFree

/-! # Finite principal covers of a prescribed rank (Theorem 22.2a)

## Implementation notes

A table satisfies the rank condition when some finite principal cover
admits the specified number of basis vectors on each chart. Keeping
frames as part of the data would distinguish two readings of the same
module, and one global basis would rule out locally free modules. We
compare this condition with the two properties used in Chapter 6. For the
reverse implication we retain only opens meeting the spectrum, so the
empty spectrum needs no nontriviality hypothesis on the coefficient ring.
-/

noncomputable section
universe u
namespace SHIGURE.Reconstruction.ModuleGraphs.Local

open CoefficientDescent
open scoped TensorProduct

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- A principal chart admitting the prescribed number of coordinates. -/
def Chart (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) (f : R) : Prop :=
  Nonempty (Module.Basis (Fin n) (Localization.Away f)
    (LocalizedModule (Submonoid.powers f) M))

/-- Finite principal triviality, with neither a cover nor frames chosen as data. -/
def HasRank (A : Local.{u,u} R) (n : ℕ) : Prop :=
  ∃ c : Finset R, Ideal.span (c : Set R) = ⊤ ∧ ∀ f : c, Chart A.assemble n f.val

/-- Any chart with a finite basis supplies both local properties in B.5. -/
theorem Chart.free_finite {f : R} {n : ℕ} (h : Chart M n f) :
    Module.Free (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) ∧
    Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) := by
  obtain ⟨b⟩ := h
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

/-- A principal family generating the unit ideal covers the prime spectrum. -/
private theorem covers {c : Finset R} (hc : Ideal.span (c : Set R) = ⊤)
    (p : PrimeSpectrum R) : ∃ f : c, f.val ∉ p.asIdeal := by
  by_contra h
  have e : Ideal.span (c : Set R) ≤ p.asIdeal := Ideal.span_le.mpr fun f hf => by
    by_contra hf'
    exact h ⟨⟨f, hf⟩, hf'⟩
  exact p.isPrime.ne_top (top_unique (hc ▸ e : (⊤ : Ideal R) ≤ p.asIdeal))

/-- On a principal free chart the rank of the localization equals the stalk rank
at every point of that chart, including points of nonreduced rings. -/
theorem chart_rank (h : FiniteLocallyFree R M) {f : R} (p : PrimeSpectrum R)
    (hf : f ∉ p.asIdeal)
    [Module.Free (Localization.Away f) (LocalizedModule (Submonoid.powers f) M)] :
    Module.finrank (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) =
      Module.rankAtStalk M p := by
  let S := Localization.Away f
  let N := LocalizedModule (Submonoid.powers f) M
  letI := h.finitePresentation
  letI := h.flat
  obtain ⟨q,hq⟩ : ∃ q : PrimeSpectrum S, q.comap (algebraMap R S) = p := by
    have hmem : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
      rw [PrimeSpectrum.localization_away_comap_range S f]
      exact hf
    exact hmem
  letI := q.nontrivial
  calc
    Module.finrank S N = Module.rankAtStalk N q :=
      (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := S) (M := N)) q).symm
    _ = Module.rankAtStalk (S ⊗[R] M) q :=
      congrFun (Module.rankAtStalk_eq_of_equiv
        (LocalizedModule.equivTensorProduct (Submonoid.powers f) M)) q
    _ = Module.rankAtStalk M p := by rw [Module.rankAtStalk_baseChange, hq]

/-- Local freeness and the prescribed stalk rank give a principal chart
through each point with a basis of the required size. -/
private theorem chart_at_point (h : FiniteLocallyFree R M) {n : ℕ}
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (p : PrimeSpectrum R) :
    ∃ f : R, f ∉ p.asIdeal ∧ Chart M n f := by
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨f, hf⟩ := covers hc p
  letI := (ht f).1
  letI := (ht f).2
  have rank := (chart_rank (M := M) ⟨c,hc,ht⟩ p hf).trans (hr p)
  let S := Localization.Away f.val
  have hex : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_away_comap_range S f.val]
    exact hf
  obtain ⟨q,_⟩ := hex
  letI := q.nontrivial
  exact ⟨f.val, hf, ⟨Module.finBasisOfFinrankEq S _ rank⟩⟩

/-- Over every point of a chart its specified rank is forced. -/
theorem Chart.rank {f : R} {n : ℕ} (h : Chart M n f) (hM : FiniteLocallyFree R M)
    (p : PrimeSpectrum R) (hf : f ∉ p.asIdeal) : Module.rankAtStalk M p = n := by
  let S := Localization.Away f
  have hex : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_away_comap_range S f]
    exact hf
  obtain ⟨q,_⟩ := hex
  letI := q.nontrivial
  obtain ⟨b⟩ := h
  letI := Module.Free.of_basis b
  rw [← chart_rank hM p hf, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Equivalence with the actual carrier conditions on affine families in Chapter 6. -/
theorem hasRank_iff (A : Local.{u,u} R) (n : ℕ) :
    HasRank A n ↔ FiniteLocallyFree R A.assemble ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk A.assemble p = n := by
  constructor
  · rintro ⟨c,hc,ht⟩
    have h : FiniteLocallyFree R A.assemble := ⟨c,hc,fun f => (ht f).free_finite⟩
    refine ⟨h, fun p => ?_⟩
    obtain ⟨f,hf⟩ := covers hc p
    exact (ht f).rank h p hf
  · rintro ⟨h,hr⟩
    let good : Set R := {f | Chart A.assemble n f}
    have hg : Ideal.span good = ⊤ := by
      by_contra hp
      obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ hp
      obtain ⟨f,hf,hg⟩ := chart_at_point h hr ⟨I,hI.isPrime⟩
      exact hf (hi (Ideal.subset_span (show f ∈ good from hg)))
    obtain ⟨c,hc,he⟩ := (Ideal.span_eq_top_iff_finite good).mp hg
    exact ⟨c,he,fun f => hc f.property⟩

/-- A table of the specified rank in particular recovers a finite projective module. -/
theorem HasRank.projective {A : Local.{u,u} R} {n : ℕ} (h : HasRank A n) :
    Module.Finite R A.assemble ∧ Module.Projective R A.assemble :=
  finiteLocallyFree_iff_finite_projective.mp ((A.hasRank_iff n).mp h).1

/-- The integer module passes at rank one and fails at rank two. -/
theorem integer_rank :
    HasRank (read (ModuleCat.of ℤ ℤ)) 1 ∧ ¬ HasRank (read (ModuleCat.of ℤ ℤ)) 2 := by
  let M := ModuleCat.of ℤ ℤ
  have he : (read M).assemble = M := Data.assemble_read M
  have hm : FiniteLocallyFree ℤ ℤ :=
    finiteLocallyFree_iff_finite_projective.mpr ⟨inferInstance, inferInstance⟩
  rw [hasRank_iff, hasRank_iff, he]
  change (FiniteLocallyFree ℤ ℤ ∧ ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ℤ p = 1) ∧
    ¬ (FiniteLocallyFree ℤ ℤ ∧ ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ℤ p = 2)
  rw [Module.rankAtStalk_self]
  refine ⟨⟨hm, fun _ => rfl⟩, fun h => ?_⟩
  exact (by decide : (1 : ℕ) ≠ 2) (h.2 ⟨⊥, inferInstance⟩)

/-- Already on a single nonempty principal chart the same two ranks are distinguished. -/
theorem integer_chart : ∃ f : ℤ, Chart ℤ 1 f ∧ ¬ Chart ℤ 2 f := by
  let M := ModuleCat.of ℤ ℤ
  have he : (read M).assemble = M := Data.assemble_read M
  obtain ⟨c,hc,ht⟩ := integer_rank.1
  rw [he] at ht
  let p : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
  obtain ⟨f,hf⟩ := covers hc p
  refine ⟨f.val,ht f,fun h => ?_⟩
  have hm : FiniteLocallyFree ℤ ℤ :=
    finiteLocallyFree_iff_finite_projective.mpr ⟨inferInstance, inferInstance⟩
  have rank := h.rank hm p hf
  rw [Module.rankAtStalk_self] at rank
  exact (by decide : (1 : ℕ) ≠ 2) rank

end SHIGURE.Reconstruction.ModuleGraphs.Local
