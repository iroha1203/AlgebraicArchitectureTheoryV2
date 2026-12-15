import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# A free resolution by generators indexed by elements (Appendix C.3)

Implementation notes. A chosen projective cover need not be free. We instead
apply the free-module counit to each successive kernel and package the chain
with its augmentation as a projective resolution.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory CategoryTheory.Limits ModuleCat

universe u
variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}

/-- The free cover of C.3, indexed by all elements of the module. -/
def cover (X : ModuleCat.{u} R) : (ModuleCat.free R).obj X ⟶ X :=
  ModuleCat.freeDesc (𝟙 (X : Type u))

/-- Evaluation of a formal generator by the counit in C.3. -/
theorem cover_generator (x : X) : cover X (ModuleCat.freeMk x) = x :=
  ModuleCat.freeDesc_apply _ x

/-- Every element has its own generator in C.3. -/
instance cover_epi (X : ModuleCat.{u} R) : Epi (cover X) :=
  (ModuleCat.epi_iff_surjective _).mpr fun x => ⟨_, cover_generator x⟩

/-- The next differential includes the free cover of the kernel. -/
def next (f : X ⟶ Y) : (ModuleCat.free R).obj ↥(kernel f) ⟶ X :=
  cover _ ≫ kernel.ι f

/-- Consecutive arrows in the construction of C.3 compose to zero. -/
theorem next_comp (f : X ⟶ Y) : next f ≫ f = 0 := by
  rw [next, Category.assoc, kernel.condition, comp_zero]

/-- The image of the new differential is exactly the preceding kernel. -/
theorem exact_next (f : X ⟶ Y) :
    (ShortComplex.mk (next f) f (next_comp f)).Exact := by
  let α : ShortComplex.mk (next f) f (next_comp f) ⟶
      ShortComplex.mk (kernel.ι f) f (kernel.condition f) :=
    { τ₁ := cover _
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := (Category.comp_id _).symm }
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  apply ShortComplex.exact_of_f_is_kernel
  apply kernelIsKernel

/-- The chain of iterated free covers, in homological degree n = cohomological
degree -n of Appendix C. -/
def freeChain (X : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.mk' ((ModuleCat.free R).obj X) _ (next (cover X))
    (fun f => ⟨_, next f, next_comp f⟩)

/-- The first differential maps onto precisely the relations of the cover. -/
theorem freeChain_d (X : ModuleCat.{u} R) :
    (freeChain X).d 1 0 = next (cover X) := by
  simp [freeChain]

/-- The kernel-cover construction is exact in every positive degree. -/
theorem freeChain_exact (X : ModuleCat.{u} R) (n : ℕ) :
    (freeChain X).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  dsimp [freeChain, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    ChainComplex.mk', ChainComplex.mk]
  simp only [ChainComplex.of_d]
  cases n <;> apply exact_next

/-- Each term is free over R, including the initial cover. -/
theorem freeChain_free (X : ModuleCat.{u} R) (n : ℕ) :
    Module.Free R ((freeChain X).X n) := by
  have hf (Y : ModuleCat.{u} R) : Module.Free R ((ModuleCat.free R).obj Y) :=
    inferInstanceAs (Module.Free R (Y →₀ R))
  obtain (_ | _ | _ | n) := n <;> apply hf

/-- The explicit free resolution of C.3, with the genuine augmentation
to X and its quasi-isomorphism. -/
def resolution (X : ModuleCat.{u} R) : ProjectiveResolution X where
  complex := freeChain X
  projective n := by
    letI := freeChain_free X n
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨cover X, by
    rw [freeChain_d, next_comp]⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact_next (cover X), by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [freeChain_d]) (by simp)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply freeChain_exact
      · apply ChainComplex.exactAt_succ_single_obj⟩

end SHIGURE.DerivedTensor
