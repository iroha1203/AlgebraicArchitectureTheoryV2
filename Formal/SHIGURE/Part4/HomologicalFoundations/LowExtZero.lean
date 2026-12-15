import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtVanishing
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedDifferential
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDerivation

/-!
# Degree zero of derived Hom from the cotangent complex (Lemma C.1)

Implementation notes. Pulling back a functional along the normalization
inclusion gives a canonical representative of its Ext class. Constructing
this direction first avoids choosing representatives of cohomology classes
when checking additivity.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)

/-- The degree-zero cocycle test of Lemma C.1 detects every relation
because normalized degree one surjects onto the conormal module. -/
theorem mem_dual_ker_iff_closed (f : (presentation A 0).CotangentSpace →ₗ[A] M) :
    f ∈ LinearMap.ker (Conormal.dual (presentation A 0) M) ↔
      (f.comp (zeroEquiv A).toLinearMap).comp ((full A).d 1 0).hom = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    exact (congrArg f (toRelation_d A x)).symm.trans (DFunLike.congr_fun h (toRelation A x))
  · intro h
    apply LinearMap.ext
    intro r
    obtain ⟨x, rfl⟩ := toRelation_surjective A r
    exact (congrArg f (toRelation_d A x)).trans (DFunLike.congr_fun h x)

/-- The inverse comparison of Lemma C.1 sends a functional in the kernel
to the class of its restriction to normalized forms. -/
private def kernelToExtZero :
    LinearMap.ker (Conormal.dual (presentation A 0) M) →+ extGroup A M 0 where
  toFun f := extClass A M 0 (f.val.comp (zeroEquiv A).toLinearMap)
    ((mem_dual_ker_iff_closed A M f.val).mp f.property)
  map_zero' := (extClass_zero_iff A M 0 (by rw [LinearMap.zero_comp])).mpr rfl
  map_add' f g := extClass_add A M 0 (f.val.comp (zeroEquiv A).toLinearMap)
    (g.val.comp (zeroEquiv A).toLinearMap)
    ((mem_dual_ker_iff_closed A M f.val).mp f.property)
    ((mem_dual_ker_iff_closed A M g.val).mp g.property)

/-- Lemma C.1 identifies degree zero for any coefficient module with the
kernel of the dual conormal differential of the standard presentation. -/
def extZeroKernel :
    extGroup A M 0 ≃+ LinearMap.ker (Conormal.dual (presentation A 0) M) := by
  refine (AddEquiv.ofBijective (kernelToExtZero A M) ⟨?_, ?_⟩).symm
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have h := (extClass_zero_iff A M (f.val.comp (zeroEquiv A).toLinearMap)
      ((mem_dual_ker_iff_closed A M f.val).mp f.property)).mp hf
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (zeroEquiv A).surjective x
    exact DFunLike.congr_fun h y
  · intro x
    obtain ⟨f, hf, rfl⟩ := extClass_surjective A M 0 x
    obtain ⟨g, rfl⟩ : ∃ g : (presentation A 0).CotangentSpace →ₗ[A] M,
        g.comp (zeroEquiv A).toLinearMap = f := by
      refine ⟨f.comp (zeroEquiv A).symm.toLinearMap, ?_⟩
      apply LinearMap.ext
      intro y
      exact congrArg f ((zeroEquiv A).symm_apply_apply y)
    exact ⟨⟨g, (mem_dual_ker_iff_closed A M g).mpr hf⟩, rfl⟩

/-- Evaluate the inverse of the kernel comparison on a functional in Lemma C.1. -/
theorem extZeroKernel_symm_apply (f : LinearMap.ker (Conormal.dual (presentation A 0) M)) :
    (extZeroKernel A M).symm f = extClass A M 0 (f.val.comp (zeroEquiv A).toLinearMap)
      ((mem_dual_ker_iff_closed A M f.val).mp f.property) := rfl

section
variable [Module k M] [IsScalarTower k A M]

/-- The degree-zero formula of Lemma C.1 for an arbitrary A-module M,
with its scalar action restricted from A to k. -/
def extZeroDerivation : extGroup A M 0 ≃+ Derivation k A M :=
  (extZeroKernel A M).trans (Conormal.kernelEquiv (presentation A 0) M).toAddEquiv

/-- The inverse in Lemma C.1 pulls the derivation back to the standard
presentation before forming its degree-zero class. -/
theorem extZeroDerivation_symm_apply (D : Derivation k A M) :
    (extZeroDerivation A M).symm D =
      (extZeroKernel A M).symm ((Conormal.kernelEquiv (presentation A 0) M).symm D) := rfl

end

/-- The degree-zero formula with only the A-module supplied, using the
canonical restriction of scalars along the structure map of A. -/
def extZero :
    letI := Module.compHom M (algebraMap k A)
    letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    extGroup A M 0 ≃+ Derivation k A M := by
  letI := Module.compHom M (algebraMap k A)
  letI : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact extZeroDerivation A M

end SHIGURE.Cotangent
