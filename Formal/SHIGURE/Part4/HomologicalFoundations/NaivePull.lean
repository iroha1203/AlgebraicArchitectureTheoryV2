import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveDual

/-!
# Change of presentation for the obstruction module of Lemma C.1

Implementation notes. Precomposition on conormal modules descends along the
dual differential by the chain map identity. Using the quotient map directly
keeps the formula on residuals available for Theorem 12.2. A comparison via
abstract cohomology alone would also require computing this formula.
-/

noncomputable section
namespace SHIGURE.Conormal
open Algebra Algebra.Extension

universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {P Q T : Extension.{u} k A} (M : Type u) [AddCommGroup M] [Module A M]

/-- In the cokernel of Lemma C.1 one can test equalities on residual maps. -/
theorem obstruction_surjective (P : Extension.{u} k A) :
    Function.Surjective (obstruction P M) :=
  (LinearMap.range (dual P M)).mkQ_surjective

/-- Pullback in Lemma C.1 sends corrections to corrections by naturality of
the conormal differential. -/
def pull (f : P.Hom Q) : Obstruction Q M →ₗ[A] Obstruction P M :=
  (LinearMap.range (dual Q M)).mapQ (LinearMap.range (dual P M))
    ((Cotangent.map f).lcomp A M) (by
      rintro _ ⟨h, rfl⟩
      refine ⟨h.comp (CotangentSpace.map f), ?_⟩
      exact LinearMap.ext fun x => congrArg h (CotangentSpace.map_cotangentComplex f x))

/-- Formula on a representative of the obstruction in Lemma C.1. -/
theorem pull_obstruction (f : P.Hom Q) (r : Q.Cotangent →ₗ[A] M) :
    pull M f (obstruction Q M r) = obstruction P M (r.comp (Cotangent.map f)) := rfl

/-- The identity lift in Lemma C.1 fixes every obstruction class. -/
theorem pull_id (P : Extension.{u} k A) : pull M (.id P) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := obstruction_surjective M P x
  rw [pull_obstruction, Cotangent.map_id, LinearMap.comp_id, LinearMap.id_apply]

/-- Successive changes of presentation in Lemma C.1 act contravariantly. -/
theorem pull_comp (f : P.Hom Q) (g : Q.Hom T) :
    pull M (g.comp f) = (pull M f).comp (pull M g) := by
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := obstruction_surjective M T x
  rw [LinearMap.comp_apply, pull_obstruction, pull_obstruction, pull_obstruction,
    Cotangent.map_comp, LinearMap.restrictScalars_self, LinearMap.comp_assoc]

/-- The derivation measuring the difference of two lifts gives an explicit
correction, so the pullback of Lemma C.1 is independent of the lift. -/
theorem pull_eq (f g : P.Hom Q) : pull M f = pull M g := by
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := obstruction_surjective M Q x
  rw [pull_obstruction, pull_obstruction, ← sub_eq_zero, ← map_sub, obstruction_zero_iff,
    ← LinearMap.comp_sub, Cotangent.map_sub_map]
  exact ⟨r.comp (f.sub g), rfl⟩

/-- Opposite lifts in Lemma C.1 induce mutually inverse pullbacks, even when
their composites differ from the identity as ring maps. -/
def pullEquiv (f : P.Hom Q) (g : Q.Hom P) : Obstruction Q M ≃ₗ[A] Obstruction P M :=
  LinearEquiv.ofLinear (pull M f) (pull M g)
    (by rw [← pull_comp, pull_eq M (g.comp f) (.id P), pull_id])
    (by rw [← pull_comp, pull_eq M (f.comp g) (.id Q), pull_id])

variable {ι κ : Type u} (S : Generators k A ι) (U : Generators k A κ)

/-- For polynomial presentations, lifts in both directions are supplied by
the generators, yielding the comparison of cokernels in Lemma C.1. -/
def presentationPullEquiv :
    Obstruction U.toExtension M ≃ₗ[A] Obstruction S.toExtension M :=
  pullEquiv M (Generators.defaultHom S U).toExtensionHom
    (Generators.defaultHom U S).toExtensionHom

/-- Any lift over the algebra computes the same presentation comparison on
the residual class of Theorem 12.2. -/
theorem presentationPullEquiv_obstruction (f : S.toExtension.Hom U.toExtension)
    (r : U.toExtension.Cotangent →ₗ[A] M) :
    presentationPullEquiv M S U (obstruction U.toExtension M r) =
      obstruction S.toExtension M (r.comp (Cotangent.map f)) := by
  change pull M (Generators.defaultHom S U).toExtensionHom (obstruction U.toExtension M r) = _
  rw [pull_eq M _ f, pull_obstruction]

end SHIGURE.Conormal
