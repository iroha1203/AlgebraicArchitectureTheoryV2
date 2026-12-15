import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionTor
import Formal.SHIGURE.Part4.HomologicalFoundations.TorChange

/-!
# Scalar compatibility in Proposition C.10

Implementation notes. In the category of R-modules the action of s in S
on Tor is induced by multiplication on the resolved variable. Compute this
action on cokernel representatives, using naturality in the first variable
to check that it is the ordinary S-action on the intersection increment.
-/

noncomputable section
namespace SHIGURE.Intersection
open CategoryTheory MonoidalCategory SHIGURE.DerivedTensor
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}

/-- The degree-zero comparison is natural in the resolved variable too. -/
theorem torZero_first (f : X ⟶ Y) (M : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) 0).map f).app M ≫ (torZeroIso Y M).hom =
      (torZeroIso X M).hom ≫ (tensor M).map f := by
  have e (A : ModuleCat.{u} R) :
      (torZeroIso A M).hom = (tensor M).fromLeftDerivedZero.app A :=
    (ProjectiveResolution.fromLeftDerivedZero_eq (resolution A) (tensor M)).symm
  rw [e, e]
  exact (tensor M).fromLeftDerivedZero.naturality f

/-- First-variable naturality of the actual connecting map in C.10. -/
theorem connecting_first (f : X ⟶ Y) {L : ShortComplex (ModuleCat.{u} R)} (h : L.ShortExact) :
    ((Tor' (ModuleCat.{u} R) 1).map f).app L.X₃ ≫ connecting Y h =
      connecting X h ≫ (tensor L.X₁).map f := by
  rw [connecting, connecting, ← Category.assoc, ← delta_first (resolution X) (resolution Y)
    f h 0, Category.assoc, torZero_first, Category.assoc]

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Acting by a scalar in the resolved variable acts by that scalar in
the tensor target of C.10. -/
theorem tensor_smul (M : ModuleCat.{u} R) (s : S) (x : S ⊗[R] M) :
    ((tensor M).map (ModuleCat.ofHom (Algebra.lmul R S s))).hom x = s • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul => rfl
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

variable {M : Type u} [AddCommGroup M] [Module R M] (U V : Submodule R M)

/-- C.10 is S-linear. Applying Tor to multiplication by s on S, then
taking the cokernel class, multiplies the corresponding increment by s. -/
theorem intersectionTor_smul (s : S) (z : tor (ModuleCat.of R S) (pair U V).X₃ 1) :
    (intersectionTor S U V).symm (Submodule.Quotient.mk
      (((Tor' (ModuleCat.{u} R) 1).map (ModuleCat.ofHom (Algebra.lmul R S s))).app
        (pair U V).X₃ |>.hom z)) =
      s • (intersectionTor S U V).symm (Submodule.Quotient.mk z) := by
  apply (gainEquiv S U V).injective
  rw [map_smul]
  apply Subtype.ext
  rw [intersectionTor_symm_mk, Submodule.coe_smul_of_tower, intersectionTor_symm_mk]
  let f := ModuleCat.ofHom (Algebra.lmul R S s)
  have h := congrArg (fun g => ModuleCat.Hom.hom g z)
    (connecting_first f (pair_shortExact U V))
  exact h.trans (tensor_smul S (pair U V).X₁ s _)

end SHIGURE.Intersection
