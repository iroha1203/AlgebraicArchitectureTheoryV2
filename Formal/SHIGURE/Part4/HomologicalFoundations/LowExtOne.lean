import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtVanishing
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedDifferential
import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDual
import Mathlib.LinearAlgebra.LeftExact

/-!
# The degree-one class of a map on relations (Lemma C.1)

Implementation notes. Pulling back along `toRelation` gives a cocycle
on the full cotangent complex without choosing a section of the
surjection onto the conormal module. The kernel calculation then
identifies the relations among these representatives.
-/

noncomputable section
namespace SHIGURE.Cotangent
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)

/-- The exact sequence for the truncation in C.1 makes the representative
used by `oneClass` a cocycle for every coefficient module. -/
private theorem oneClass_closed (f : (presentation A 0).Cotangent →ₗ[A] M) :
    (f.comp (toRelation A)).comp ((full A).d 2 1).hom = 0 := by
  rw [LinearMap.comp_assoc, (toRelation_exact A).linearMap_comp_eq_zero, LinearMap.comp_zero]

/-- The class in Lemma C.1 of a map from the relations of the standard
polynomial presentation to an arbitrary coefficient module. -/
def oneClass : ((presentation A 0).Cotangent →ₗ[A] M) →+ extGroup A M 1 :=
  AddMonoidHom.mk' (fun f => extClass A M 1 (f.comp (toRelation A)) (oneClass_closed A M f))
    (fun f g => extClass_add A M 1 (f.comp (toRelation A)) (g.comp (toRelation A))
      (oneClass_closed A M f) (oneClass_closed A M g))

/-- For any coefficients in C.1, left exactness of Hom lets every
degree-one cocycle descend to the domain of `oneClass`. -/
theorem oneClass_surjective : Function.Surjective (oneClass A M) := by
  intro x
  obtain ⟨g, hg, hx⟩ := extClass_surjective A M 1 x
  have h := LinearMap.exact_lcomp_of_exact_of_surjective M
    (toRelation_exact A) (toRelation_surjective A)
  obtain ⟨f, rfl⟩ := (h g).mp hg
  exact ⟨f, hx⟩

/-- For the standard presentation in C.1, the kernel of `oneClass` is
the image of the dual conormal differential for any coefficients. -/
theorem oneClass_zero_iff (f : (presentation A 0).Cotangent →ₗ[A] M) :
    oneClass A M f = 0 ↔ f ∈ LinearMap.range (Conormal.dual (presentation A 0) M) := by
  change extClass A M 1 (f.comp (toRelation A)) (oneClass_closed A M f) = 0 ↔ _
  rw [extClass_one_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.comp (zeroEquiv A).symm.toLinearMap, LinearMap.ext fun r => ?_⟩
    obtain ⟨x, rfl⟩ := toRelation_surjective A r
    change g ((zeroEquiv A).symm ((presentation A 0).cotangentComplex (toRelation A x))) =
      f (toRelation A x)
    rw [toRelation_d]
    change g ((zeroEquiv A).symm (zeroEquiv A ((full A).d 1 0 x))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hg x
  · rintro ⟨g, rfl⟩
    refine ⟨g.comp (zeroEquiv A).toLinearMap, LinearMap.ext fun x => ?_⟩
    exact congrArg g (toRelation_d A x).symm

end SHIGURE.Cotangent
