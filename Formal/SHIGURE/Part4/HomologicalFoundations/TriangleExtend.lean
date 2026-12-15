import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Embedding.Extend

/-! # Regrading the short exact sequence of C.1 -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory HomologicalComplex
universe u
variable {R : Type u} [CommRing R] (S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ))

/-- The input to the derived category construction puts the total
degree n in cohomological degree -n, with zero terms elsewhere. -/
def regrade : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  S.map (ComplexShape.embeddingDownNat.extendFunctor _)

/-- In a degree of the original complex, identify the entire short
complex via the three canonical extension isomorphisms. -/
def regradeIso (n : ℕ) :
    (regrade S).map (eval _ _ (ComplexShape.embeddingDownNat.f n)) ≅
      S.map (eval _ _ n) := by
  let e := ComplexShape.embeddingDownNat
  refine ShortComplex.isoMk (S.X₁.extendXIso e (i := n) rfl) (S.X₂.extendXIso e rfl)
    (S.X₃.extendXIso e rfl) ?_ ?_
  · change _ ≫ S.f.f n = (extendMap S.f e).f (e.f n) ≫ _
    rw [extendMap_f S.f e rfl]
    simp
  · change _ ≫ S.g.f n = (extendMap S.g e).f (e.f n) ≫ _
    rw [extendMap_f S.g e rfl]
    simp

/-- Regrading preserves short exactness, including in degrees outside
the image of the original indexing set. -/
theorem regrade_shortExact (h : S.ShortExact) : (regrade S).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, rfl⟩ := hi
    exact ShortComplex.shortExact_of_iso (regradeIso S n).symm
      ((shortExact_iff_degreewise_shortExact S).mp h n)
  · push Not at hi
    exact {
      mono_f := ⟨fun _ _ _ => (S.X₁.isZero_extend_X _ _ hi).eq_of_tgt _ _⟩
      epi_g := ⟨fun _ _ _ => (S.X₃.isZero_extend_X _ _ hi).eq_of_src _ _⟩
      exact := ShortComplex.exact_of_isZero_X₂ _ (S.X₂.isZero_extend_X _ _ hi) }

end SHIGURE.Transitivity
