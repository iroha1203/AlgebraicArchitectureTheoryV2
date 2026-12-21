import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphExtension
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphMaps
import Formal.SHIGURE.Part2.Descent.ExtensionAlgebraTensor

/-! # Naturality of the graph presentation of base change (Theorem 22.2a)

## Implementation notes

A linear map sends each formal generator to a generator. We first
define that map on quotients, then identify it with the native functor
by the scalar extension unit. This avoids silently replacing one algebra
structure on the target ring by an equal structure during the comparison.
-/

noncomputable section
universe u v

namespace SHIGURE.Reconstruction.PresentedExtension

open CategoryTheory ModuleCat CoefficientDescent
open scoped ChangeOfRings TensorProduct

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    {M N P : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Induction by the finite sums of scalar multiples of graph generators. -/
@[elab_as_elim]
theorem induction {motive : Presented R S M → Prop} (x : Presented R S M)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u + v))
    (single : ∀ (s : S) (m : M), motive (s • point R S M m)) : motive x := by
  obtain ⟨f,rfl⟩ := (relations R S M).mkQ_surjective x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero
  | add u v hu hv => rw [map_add]; exact add _ _ hu hv
  | single m s => rw [← Finsupp.smul_single_one m s, map_smul]; exact single s m

/-- Scalar extension of a comparison on graph generators. -/
def map (f : M →ₗ[R] N) : Presented R S M →ₗ[S] Presented R S N :=
  lift S ((insert R S N).comp f)

/-- Normalize the extended comparison on a generator to the generator of the image. -/
@[simp] theorem map_point (f : M →ₗ[R] N) (x : M) :
    map S f (point R S M x) = point R S N (f x) := lift_point S _ x

/-- Extension respects the diagonal graph. -/
theorem map_id : map S (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply hom_ext S
  intro x
  rw [map_point, LinearMap.id_apply, LinearMap.id_apply]

/-- Extension respects graph composition. -/
theorem map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map S (g.comp f) = (map S g).comp (map S f) := by
  apply hom_ext S
  intro x
  simp only [map_point, LinearMap.comp_apply]

/-- The tensor presentation and the graph presentation agree on every extended map. -/
theorem natural (f : M →ₗ[R] N) :
    (tensorEquiv R S N).toLinearMap.comp (map S f) =
      (f.baseChange S).comp (tensorEquiv R S M).toLinearMap := by
  apply hom_ext S
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_point, tensorEquiv_point,
    LinearMap.baseChange_tmul]

/-- A functor on module tables with the stated quotient as each coefficient carrier. -/
def change : ModuleGraphs.Local.{u,u} R ⥤ ModuleCat.{u} S where
  obj A := ModuleCat.of S (Presented R S A.assemble)
  map f := ModuleCat.ofHom (map S (ModuleGraphs.Local.linear f))
  map_id A := by
    have hi : ModuleGraphs.Local.linear (𝟙 A) = LinearMap.id :=
      LinearMap.ext ModuleGraphs.Local.identity_apply
    rw [hi, map_id]
    rfl
  map_comp f g := by
    have hc : ModuleGraphs.Local.linear (f ≫ g) =
        (ModuleGraphs.Local.linear g).comp (ModuleGraphs.Local.linear f) :=
      LinearMap.ext (ModuleGraphs.Local.compose_apply f g)
    rw [hc, map_comp]
    rfl

/-- The concrete comparison to the usual tensor presentation. -/
def comparison (A : ModuleGraphs.Local.{u,u} R) :
    (change S).obj A ≅ ModuleCat.of S (S ⊗[R] A.assemble) :=
  (tensorEquiv R S A.assemble).toModuleIso

/-- The comparison carries the graph generator to the unit tensor. -/
theorem comparison_point (A : ModuleGraphs.Local.{u,u} R) (x : A.assemble) :
    (comparison S A).hom (point R S A.assemble x) = 1 ⊗ₜ[R] x :=
  tensorEquiv_point S x

/-- Agreement with the native scalar extension functor on objects and all arrows. -/
def changeIso :
    change (R := R) S ≅ ModuleGraphs.Local.assembly R ⋙ extendScalars (algebraMap R S) :=
  NatIso.ofComponents (fun A =>
    comparison S A ≪≫ (extendScalarsTensorIso (B := S) A.assemble).symm) (by
      intro A B f
      have h : (change S).map f ≫ (comparison S B).hom =
          (comparison S A).hom ≫ ModuleCat.ofHom ((ModuleGraphs.Local.linear f).baseChange S) :=
        congrArg ModuleCat.ofHom (natural S (ModuleGraphs.Local.linear f))
      let e := extendScalarsTensorIso (B := S) B.assemble
      apply (cancel_mono e.hom).mp
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.comp_map]
      rw [Iso.inv_hom_id, Category.comp_id]
      unfold e
      have hn : (extendScalars (algebraMap R S)).map ((ModuleGraphs.Local.assembly R).map f) ≫
          (extendScalarsTensorIso (B := S) B.assemble).hom =
          (extendScalarsTensorIso (B := S) A.assemble).hom ≫
            ModuleCat.ofHom ((ModuleGraphs.Local.linear f).baseChange S) :=
        extendScalarsTensorIso_natural (B := S) (M := A.assemble) (N := B.assemble)
          ((ModuleGraphs.Local.assembly R).map f)
      rw [hn, Iso.inv_hom_id_assoc]
      exact h)

end SHIGURE.Reconstruction.PresentedExtension
