import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtOne
import Formal.SHIGURE.Part4.HomologicalFoundations.NaivePull
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# First Ext for an arbitrary presentation (Lemma C.1)

Quotient the functionals on relations by those extending to differentials.
The standard polynomial resolution gives a representative in the full Hom
complex. Pullback along a lift gives the same comparison for every other
presentation.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Algebra Conormal
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)
  {ι κ : Type u}

/-- The subgroup by which (C.1) takes the quotient is the kernel of the
map to the cohomology of the full Hom complex. -/
theorem oneClass_ker :
    (LinearMap.range (dual (presentation A 0) M)).toAddSubgroup = (oneClass A M).ker := by
  ext f
  exact (oneClass_zero_iff A M f).symm

/-- The actual cokernel for the standard presentation computes Ext¹. -/
def standardExtOne : Obstruction (presentation A 0) M ≃+ extGroup A M 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (oneClass_ker A M)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (oneClass_surjective A M))

/-- A functional is sent to the class obtained from that very representative. -/
theorem standardExtOne_apply (f : (presentation A 0).Cotangent →ₗ[A] M) :
    standardExtOne A M (obstruction (presentation A 0) M f) = oneClass A M f := rfl

/-- The comparison from the cokernel of an arbitrary polynomial presentation. -/
def toExtOne (S : Generators k A ι) : Obstruction S.toExtension M ≃+ extGroup A M 1 :=
  (presentationPullEquiv M (generators A 0) S).toAddEquiv.trans (standardExtOne A M)

/-- The first Ext formula of Lemma C.1 for any polynomial presentation. -/
def extOne (S : Generators k A ι) : extGroup A M 1 ≃+ Obstruction S.toExtension M :=
  (toExtOne A M S).symm

/-- Every lift over A gives the same class in the full Hom complex. -/
theorem toExtOne_natural (S : Generators k A ι) (T : Generators k A κ)
    (f : S.toExtension.Hom T.toExtension) (y : Obstruction T.toExtension M) :
    toExtOne A M S (Conormal.pull M f y) = toExtOne A M T y := by
  let s := (Generators.defaultHom (generators A 0) S).toExtensionHom
  let t := (Generators.defaultHom (generators A 0) T).toExtensionHom
  change standardExtOne A M (Conormal.pull M s (Conormal.pull M f y)) =
    standardExtOne A M (Conormal.pull M t y)
  rw [← LinearMap.comp_apply, ← pull_comp, pull_eq M (f.comp s) t]

end SHIGURE.Cotangent
