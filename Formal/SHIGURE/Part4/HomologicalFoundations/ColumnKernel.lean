import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyKernel

/-! # Acyclic kernels of surjective quasi-isomorphisms (C.1)

## Implementation notes

The comparison of the absolute forms uses two projections out of a
second resolution. Each projection is degreewise surjective. To assemble
those comparisons over the remaining simplicial index, we first turn
the homology sequence into a lifting statement inside the kernel.
-/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u

/-- The homology of the kernel vanishes. The connecting map into degree
n vanishes by surjectivity at n + 1. Injectivity at n then suffices. -/
theorem acyclic_left_of_quasiIso {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex (ChainComplex C ℕ)} (hs : S.ShortExact) (hq : QuasiIso S.g) :
    S.X₁.Acyclic := by
  intro n
  rw [exactAt_iff_isZero_homology]
  have hm : Mono (homologyMap S.f n) := by
    apply (hs.homology_exact₁ (n+1) n rfl).mono_g
    change hs.δ (n+1) n rfl = 0
    rw [← cancel_epi (homologyMap S.g (n+1)), hs.comp_δ, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (homologyMap S.f n), Category.id_comp, zero_comp,
    ← cancel_mono (homologyMap S.g n), ← homologyMap_comp, S.zero, homologyMap_zero, zero_comp]

/-- A cycle killed by a surjective quasi-isomorphism has a primitive
which is also killed by that same morphism. -/
theorem lift_in_kernel {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (hs : ∀ n, Function.Surjective (f.f n)) (hq : QuasiIso f)
    (n : ℕ) (x : K.X n) (hx : f.f n x = 0)
    (hc : ∀ m, n = m+1 → K.d n m x = 0) :
    ∃ y : K.X (n+1), f.f (n+1) y = 0 ∧ K.d (n+1) n y = x := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_kernel f
    mono_f := inferInstanceAs (Mono (kernel.ι f))
    epi_g := epi_of_epi_f f (fun n => (ModuleCat.epi_iff_surjective _).mpr (hs n)) }
  have he := (shortExact_iff_degreewise_shortExact S).mp hS
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp (he n).exact x hx
  change S.f.f n z = x at hz
  have hn := acyclic_left_of_quasiIso hS hq n
  let m := (ComplexShape.down ℕ).next n
  rw [S.X₁.exactAt_iff' (n+1) n m (ChainComplex.prev ℕ n) rfl, ShortComplex.moduleCat_exact_iff] at hn
  have hz' : S.X₁.d n m z = 0 := by
    by_cases e : n = m+1
    · have hi : Function.Injective (S.f.f m) := (he m).moduleCat_injective_f
      apply hi
      rw [← ModuleCat.comp_apply, ← S.f.comm, ModuleCat.comp_apply, hz, hc m e, map_zero]
    · rw [S.X₁.shape n m (fun h => e (Eq.symm h))]
      rfl
  obtain ⟨w, hw⟩ := hn z hz'
  change S.X₁.d (n+1) n w = z at hw
  refine ⟨S.f.f (n+1) w, (S.map (HomologicalComplex.eval _ _ _)).moduleCat_zero_apply w, ?_⟩
  change S.X₂.d (n+1) n _ = x
  rw [← ModuleCat.comp_apply, S.f.comm, ModuleCat.comp_apply, hw, hz]

end SHIGURE.Transitivity.Grid
