import Formal.SHIGURE.Part5.Diagnostics.ConfluenceTotal
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# 命題16.10　診断複体の圏での有限完全列

## Implementation notes

全セルの縮約を一つの自然な縮約に組み合わせる必要を避けるため、複体の圏での完全性を次数ごとに判定する。交差次数の上限には全ブロックの個数を使い、共通部分が空のセルも許す。
-/

open CategoryTheory Finset
open scoped Classical
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι : Type u} [Fintype ι] {T : Type*} {K : Cells.{v}} (U : Support K T)
  (h : U.FaceMono) (A : ι → Set T) (n : ℕ)

open CategoryTheory.Limits
variable [LinearOrder ι] (Λ : Type r) [CommRing Λ]

/-- 命題16.10 の和集合から単独の各ブロックへの制限は単射である。 -/
theorem differential_mono : Mono (differential U h A 0 Λ) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  rw [ModuleCat.mono_iff_injective]
  by_cases h₀ : i = 0
  · subst i; exact alternating_zero_injective A U.v Λ
  by_cases h₁ : i = 1
  · subst i; exact alternating_zero_injective A U.e Λ
  by_cases h₂ : i = 2
  · subst i; exact alternating_zero_injective A U.f Λ
  haveI : Subsingleton (((intersections U h A 0).cochains Λ).X i) :=
    ModuleCat.subsingleton_of_isZero
      (Three.isZero_X ((intersections U h A 0).short Λ) i h₀ h₁ h₂)
  exact fun _ _ _ => Subsingleton.elim _ _

/-- 命題16.10 の各交差次数での完全性。任意の有限ブロック族と係数環を許す。 -/
theorem differential_exact :
    (ShortComplex.mk _ _ (differential_comp U h A n Λ)).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro i
  by_cases h₀ : i = 0
  · subst i
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact alternating_exact A n U.v Λ
  by_cases h₁ : i = 1
  · subst i
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact alternating_exact A n U.e Λ
  by_cases h₂ : i = 2
  · subst i
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact alternating_exact A n U.f Λ
  exact ShortComplex.exact_of_isZero_X₂ _
    (Three.isZero_X ((intersections U h A (n+1)).short Λ) i h₀ h₁ h₂)

/-- 命題16.10 の有限 Mayer–Vietoris 複体は増大項を含む全次数で完全である。 -/
theorem mayerVietoris_exactAt : (mayerVietoris U h A Λ).ExactAt n := by
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_mono _ ((mayerVietoris U h A Λ).shape 0 0 (by simp))).mpr
    change Mono ((mayerVietoris U h A Λ).d 0 1)
    rw [mayerVietoris_d]
    exact differential_mono U h A Λ
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
    apply (ShortComplex.exact_iff_of_iso
      (S₂ := ShortComplex.mk _ _ (differential_comp U h A n Λ)) ?_).mpr
    · exact differential_exact U h A n Λ
    · refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact (mayerVietoris_d U h A n Λ).symm
      · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact (mayerVietoris_d U h A (n+1) Λ).symm

/-- 命題16.10 の合流する値の総数から得られる有限長の上限。 -/
theorem mayerVietoris_isZero (hn : Fintype.card ι < n) :
    IsZero ((mayerVietoris U h A Λ).X n) := by
  rw [mayerVietoris_X]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Three.hom_ext
  · haveI : Subsingleton (((intersections U h A n).cochains Λ).X 0) :=
      occurrence_subsingleton A n U.v Λ hn
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  · haveI : Subsingleton (((intersections U h A n).cochains Λ).X 1) :=
      occurrence_subsingleton A n U.e Λ hn
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  · haveI : Subsingleton (((intersections U h A n).cochains Λ).X 2) :=
      occurrence_subsingleton A n U.f Λ hn
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

end SHIGURE.Diagnostic.Confluence
