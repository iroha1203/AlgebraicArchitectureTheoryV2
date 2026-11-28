import Formal.SHIGURE.Part2.Schemes.ConstantRank
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Selecting basis columns over local rings

Nakayama's lemma and flatness lift a residue-field basis selected from the
original named generators. Reindexing by `Fin n` keeps the original column
indices and includes the empty basis when the target has rank zero.
-/

namespace SHIGURE.MinimalScheme

open Module CategoryTheory

noncomputable section
universe u

/-- API for the basis-column cover in Construction 6.4: a finite generating
family of a finitely presented flat module over a local ring contains a
basis with exactly the prescribed number of columns. -/
theorem exists_selected_basis_of_span_eq_top
    {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Module.Flat R M]
    {m n : ℕ} (v : Fin m → M) (spans : Submodule.span R (Set.range v) = ⊤)
    (rank : Module.finrank R M = n) :
    ∃ (j : Fin n ↪ Fin m) (b : Basis (Fin n) R M), ∀ i, b i = v (j i) := by
  classical
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat v spans
  letI : Finite κ := Module.Finite.finite_basis b
  letI : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = n := (Module.finrank_eq_card_basis b).symm.trans rank
  let e : κ ≃ Fin n := Fintype.equivFinOfCardEq card
  have injective : Function.Injective a := by
    intro x y h
    apply b.injective
    rw [hb x, hb y, h]
  let j : Fin n ↪ Fin m := ⟨a ∘ e.symm, injective.comp e.symm.injective⟩
  refine ⟨j, b.reindex e, ?_⟩
  intro i
  simpa only [Basis.reindex_apply, j, Function.Embedding.coeFn_mk, Function.comp_apply]
    using hb (e.symm i)

/-- API for selected generator maps: surjectivity of the full finite
linear-combination map yields an injective choice of columns whose map
is still surjective. This applies to rank zero as well. -/
theorem exists_selected_columns_surjective
    {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Module.Flat R M]
    {m n : ℕ} (v : Fin m → M)
    (surjective : Function.Surjective (Fintype.linearCombination R v))
    (rank : Module.finrank R M = n) :
    ∃ j : Fin n ↪ Fin m,
      Function.Surjective (Fintype.linearCombination R (fun i => v (j i))) := by
  obtain ⟨j, b, hb⟩ := exists_selected_basis_of_span_eq_top v
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination R v).mpr surjective) rank
  refine ⟨j, (span_range_eq_top_iff_surjective_fintypeLinearCombination R (fun i => v (j i))).mp ?_⟩
  have family : (fun i => v (j i)) = b := (funext hb).symm
  rw [family]
  exact b.span_eq

/-- API for a full surjection from a finite free module: the original
standard-basis column images contain a basis indexed by the target rank. -/
theorem exists_selected_basis_of_surjective
    {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Module.Flat R M]
    {m n : ℕ} (f : (Fin m → R) →ₗ[R] M) (surjective : Function.Surjective f)
    (rank : Module.finrank R M = n) :
    ∃ (j : Fin n ↪ Fin m) (b : Basis (Fin n) R M),
      ∀ i, b i = f (Pi.single (j i) 1) := by
  classical
  let v : Fin m → M := fun i => f ((Pi.basisFun R (Fin m)) i)
  have spans : Submodule.span R (Set.range v) = ⊤ := by
    change Submodule.span R (Set.range (f ∘ Pi.basisFun R (Fin m))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun R (Fin m)).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr surjective]
  obtain ⟨j, b, hb⟩ := exists_selected_basis_of_span_eq_top v spans rank
  refine ⟨j, b, ?_⟩
  intro i
  simpa only [v, Pi.basisFun_apply] using hb i

end
end SHIGURE.MinimalScheme
