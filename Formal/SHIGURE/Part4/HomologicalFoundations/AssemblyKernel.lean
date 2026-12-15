import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The acyclic kernel criterion for the augmentation in Appendix C.1

The edge map of a first quadrant total complex can be tested on elements.
Passing to the categorical kernel puts this test in the form required by
the long exact sequence of homology.
-/

namespace SHIGURE.Transitivity.Grid

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

/-- In the short exact sequence of an augmentation, acyclicity of the first
term makes the projection a quasi-isomorphism. At an endpoint the projection
is already epic on homology by degreewise surjectivity. -/
private theorem quasiIso_of_acyclic_left {C ι : Type*} [Category* C] [Abelian C]
    {c : ComplexShape ι} {S : ShortComplex (HomologicalComplex C c)}
    (hS : S.ShortExact) (h : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap S.g i) :=
    (hS.homology_exact₂ i).mono_g (by apply (h i).isZero_homology.eq_of_src)
  have he : Epi (homologyMap S.g i) := by
    by_cases hi : ∃ j, c.Rel i j
    · obtain ⟨j, hij⟩ := hi
      exact (hS.homology_exact₃ i j hij).epi_f (by apply (h j).isZero_homology.eq_of_tgt)
    · have := hS.epi_g
      exact epi_homologyMap_of_epi_of_not_rel S.g i (fun j hj => hi ⟨j, hj⟩)
  exact isIso_of_mono_of_epi _

/-- Appendix C.1, elementwise criterion for the total complex augmentation.
Degreewise surjectivity gives the short exact sequence. A primitive in the
kernel for each kernel cycle then gives acyclicity, including degree zero. -/
theorem quasiIso_of_kernel {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (hs : ∀ n, Function.Surjective (f.f n))
    (hk : ∀ n (x : K.X n), f.f n x = 0 → (∀ m, n = m + 1 → K.d n m x = 0) →
      ∃ y : K.X (n + 1), f.f (n + 1) y = 0 ∧ K.d (n + 1) n y = x) :
    QuasiIso f := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_kernel f
    mono_f := inferInstanceAs (Mono (kernel.ι f))
    epi_g := epi_of_epi_f f (fun n => (ModuleCat.epi_iff_surjective _).mpr (hs n)) }
  have he := (shortExact_iff_degreewise_shortExact S).mp hS
  refine quasiIso_of_acyclic_left hS ?_
  intro n
  rw [S.X₁.exactAt_iff' (n + 1) n _ (ChainComplex.prev ℕ n) rfl,
    ShortComplex.moduleCat_exact_iff]
  change ∀ x : S.X₁.X n, S.X₁.d n ((ComplexShape.down ℕ).next n) x = 0 →
    ∃ z : S.X₁.X (n + 1), S.X₁.d (n + 1) n z = x
  intro x hx
  have hx₀ : f.f n (S.f.f n x) = 0 :=
    (S.map (HomologicalComplex.eval _ _ n)).moduleCat_zero_apply x
  have hx' : ∀ m, n = m + 1 → K.d n m (S.f.f n x) = 0 := by
    intro m hnm
    rw [(ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk n m hnm.symm)] at hx
    change S.X₂.d n m (S.f.f n x) = 0
    rw [← ModuleCat.comp_apply, S.f.comm, ModuleCat.comp_apply, hx]
    exact map_zero (S.f.f m).hom
  obtain ⟨y, hy, hdy⟩ := hk n _ hx₀ hx'
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp (he (n + 1)).exact y hy
  change S.f.f (n + 1) z = y at hz
  have hinj : Function.Injective (S.f.f n) := (he n).moduleCat_injective_f
  refine ⟨z, hinj ?_⟩
  rw [← ModuleCat.comp_apply, ← S.f.comm, ModuleCat.comp_apply, hz]
  exact hdy

end SHIGURE.Transitivity.Grid
