import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPullbackCarriers
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualFreePullbackSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLocalization

/-! # Original input sections under actual structural pullback

Every comparison is formed from the original affine interpretation, the
native pullback adjunction unit, and the original type transition.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualInputPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualComparisons ResidualTransport ResidualLocalization ResidualPullbackCarriers
open ResidualFreePullbackSections
open scoped TensorProduct Classical
universe u

/-- The actual section pull followed by an original target-module map is
semilinear over the actual map of section rings. -/
private def sectionTransport {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (N : Y.Modules) (a : (Scheme.Modules.pullback f).obj M ⟶ N)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    M.val.obj (op U.1) →ₛₗ[(f.appLE U.1 V.1 inside).hom] N.val.obj (op V.1) where
  toFun x := a.val.app (op V.1) (affinePullbackSectionsMap f M U V inside x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    letI : Module Γ(X, U.1) (((Scheme.Modules.pullback f).obj M).val.obj (op V.1)) :=
      Module.compHom _ (f.appLE U.1 V.1 inside).hom
    have h : affinePullbackSectionsMap f M U V inside (r • x) =
        (f.appLE U.1 V.1 inside).hom r • affinePullbackSectionsMap f M U V inside x :=
      (affinePullbackSectionsMap f M U V inside).map_smul r x
    exact (congrArg (a.val.app (op V.1)) h).trans
      ((a.val.app (op V.1)).hom.map_smul ((f.appLE U.1 V.1 inside).hom r) _)

/-- Semilinear maps from finitely supported coefficients are determined by
their values on unit basis vectors. -/
private theorem finsuppSemilinear_ext_one {R S : Type u} [CommRing R] [CommRing S]
    {ρ : R →+* S} {X N : Type u} [AddCommGroup N] [Module S N]
    (f g : (X →₀ R) →ₛₗ[ρ] N)
    (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  exact h x

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k}

/-- Read actual pullback sections through the two original input frames. -/
def affineInputPullback (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (p : LinearInputType B.ModuleSort B.SetSort) :
    p.interpret (B.affineCarriers T c U) →ₛₗ[(f.base.appLE U.1 V.1 inside).hom]
      p.interpret (B.affineCarriers T' (pullbackCommonChart admissible f c) V) :=
  (B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V p).symm.toLinearMap.comp
    ((sectionTransport f.base _ _
      (B.typeTransition admissible f c.carriers_locallySplit
        (pullbackCommonChart admissible f c).carriers_locallySplit p) U V inside).comp
      (B.affineTypeEquiv admissible T c U p).toLinearMap)

/-- The forward target frame exposes only the original native pullback map. -/
theorem affineInputPullback_affineTypeEquiv (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (p : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) :
    B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V p
      (affineInputPullback admissible f c U V inside p x) =
    (B.typeTransition admissible f c.carriers_locallySplit
      (pullbackCommonChart admissible f c).carriers_locallySplit p).val.app (op V.1)
        (affinePullbackSectionsMap f.base _ U V inside
          (B.affineTypeEquiv admissible T c U p x)) :=
  (B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V p).apply_symm_apply _

/-- Actual pullback preserves each original named free input. -/
theorem affineInputPullback_freeSet_single (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (j : B.SetSort) (x : c.Label j) :
    affineInputPullback admissible f c U V inside (.freeSet j) (Finsupp.single x 1) =
      Finsupp.single x 1 := by
  apply (B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V (.freeSet j)).injective
  rewrite [affineInputPullback_affineTypeEquiv, affineTypeEquiv_freeSet_single,
    affineTypeEquiv_freeSet_single]
  haveI : IsIso (B.setTransition f j) := admissible.2 f j
  let dst := freeFppfSetModuleSplitIso (B.setCarrier T' j)
    ((pullbackCommonChart admissible f c).carriers_locallySplit j)
    ((pullbackCommonChart admissible f c).split j)
  apply (((SheafOfModules.evaluation T'.base.ringCatSheaf (op V.1)).mapIso dst).toLinearEquiv).injective
  have h := originalFreePullback_affine_namedSection f.base (B.setCarrier T j) (B.setCarrier T' j)
    (c.carriers_locallySplit j) ((pullbackCommonChart admissible f c).carriers_locallySplit j)
    (c.split j) (asIso (B.setTransition f j)) U V inside x
  have cancel := congrArg (fun a : splitFreeModule T'.base (c.Label j) ⟶
      splitFreeModule T'.base (c.Label j) => a.val.app (op V.1)
        ((SheafOfModules.freeSection (R := T'.base.ringCatSheaf) x).val (op V.1))) dst.inv_hom_id
  exact h.trans cancel.symm

/-- Actual pullback retains each original small-sum summand. -/
theorem affineInputPullback_single (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    {I : Type u} (p : I → LinearInputType B.ModuleSort B.SetSort)
    (j : I) (x : (p j).interpret (B.affineCarriers T c U)) :
    affineInputPullback admissible f c U V inside (.sum I p) (DFinsupp.single j x) =
      DFinsupp.single j (affineInputPullback admissible f c U V inside (p j) x) := by
  apply (B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V (.sum I p)).injective
  rewrite [affineInputPullback_affineTypeEquiv, B.affineTypeEquiv_sum_single,
    B.affineTypeEquiv_sum_single, affineInputPullback_affineTypeEquiv]
  let A := fun q => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) c.carriers_locallySplit q
  let A' := fun q => linearTypeSheaf (fun s => (B.moduleCarrier s).module T')
    (B.setCarrier T') (pullbackCommonChart admissible f c).carriers_locallySplit q
  let a := fun q => B.typeTransition admissible f c.carriers_locallySplit
    (pullbackCommonChart admissible f c).carriers_locallySplit q
  change (Limits.Sigma.map (fun i => a (p i))).val.app (op V.1)
      ((inv (sigmaComparison (Scheme.Modules.pullback f.base) (fun i => A (p i)))).val.app (op V.1)
        (affinePullbackSectionsMap f.base (∐ fun i => A (p i)) U V inside
          ((Sigma.ι (fun i => A (p i)) j).val.app (op U.1)
            (B.affineTypeEquiv admissible T c U (p j) x)))) = _
  rewrite [affinePullbackSectionsMap_sigma_ι]
  exact congrArg (fun z : (Scheme.Modules.pullback f.base).obj (A (p j)) ⟶ (∐ fun i => A' (p i)) =>
    z.val.app (op V.1) (affinePullbackSectionsMap f.base (A (p j)) U V inside
      (B.affineTypeEquiv admissible T c U (p j) x))) (Limits.Sigma.ι_map (fun i => a (p i)) j)

/-- Actual pullback retains the two original factors of a pure tensor. -/
theorem affineInputPullback_tmul (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (p q : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) (y : q.interpret (B.affineCarriers T c U)) :
    affineInputPullback admissible f c U V inside (.tensor p q) (x ⊗ₜ[Γ(T.base, U.1)] y) =
      affineInputPullback admissible f c U V inside p x ⊗ₜ[Γ(T'.base, V.1)]
        affineInputPullback admissible f c U V inside q y := by
  apply (B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V (.tensor p q)).injective
  rewrite [affineInputPullback_affineTypeEquiv, B.affineTypeEquiv_tensor_pure,
    B.affineTypeEquiv_tensor_pure]
  change (tensorModuleMap _ _).val.app (op V.1)
    ((pullbackTensorMap f.base _ _).val.app (op V.1)
      (affinePullbackSectionsMap f.base _ U V inside
        (tensorModulePure _ _ (op U.1) _ _))) = _
  rewrite [affinePullbackSectionsMap_tensor_pure, tensorModuleMap_pure,
    affineInputPullback_affineTypeEquiv, affineInputPullback_affineTypeEquiv]
  rfl

/-- The original scalar-extension input is the actual affine sheaf pullback
on every written type, with the original primitive module and set transitions. -/
theorem affinePullbackCarrierIso_inputUnit (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (p : LinearInputType B.ModuleSort B.SetSort) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
      (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    carrierInputUnit (B.affineCarriers T c U)
      (B.affineCarriers T' (pullbackCommonChart admissible f c) V)
      (affinePullbackCarrierIso admissible f c U V inside) p =
        affineInputPullback admissible f c U V inside p := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  induction p with
  | scalar =>
      apply LinearMap.ext
      intro x
      apply (B.affineTypeEquiv admissible T' (pullbackCommonChart admissible f c) V .scalar).injective
      rewrite [affineInputPullback_affineTypeEquiv]
      change (algebraMap Γ(T.base, U.1) Γ(T'.base, V.1) x) * 1 =
        (RealizationFamilies.unitModulePullbackIso f.base).hom.val.app (op V.1)
          (affinePullbackSectionsMap f.base (unitModule T.base) U V inside x)
      exact (mul_one _).trans (affinePullbackSectionsMap_unit f.base U V inside x).symm
  | module s =>
      ext x
      exact affinePullbackCarrierIso_module_unit admissible f c U V inside s x
  | freeSet j =>
      apply finsuppSemilinear_ext_one
      intro x
      have hf : carrierInputUnit (B.affineCarriers T c U)
          (B.affineCarriers T' (pullbackCommonChart admissible f c) V)
          (affinePullbackCarrierIso admissible f c U V inside) (.freeSet j) (Finsupp.single x 1) =
          Finsupp.single x 1 := by
        change Copying.copyBaseChangeLinear Γ(T'.base, V.1) (c.Label j)
          (1 ⊗ₜ[Γ(T.base, U.1)] Finsupp.single x 1) = Finsupp.single x 1
        exact Copying.copyBaseChangeLinear_one_tmul_stateBasis Γ(T'.base, V.1) x
      exact hf.trans (affineInputPullback_freeSet_single admissible f c U V inside j x).symm
  | sum I p hp =>
      apply LinearMap.toAddMonoidHom_injective
      apply DFinsupp.addHom_ext
      intro j x
      change carrierInputUnit (B.affineCarriers T c U)
          (B.affineCarriers T' (pullbackCommonChart admissible f c) V)
          (affinePullbackCarrierIso admissible f c U V inside) (.sum I p) (DFinsupp.single j x) =
        affineInputPullback admissible f c U V inside (.sum I p) (DFinsupp.single j x)
      rewrite [carrierInputUnit_single, affineInputPullback_single]
      exact congrArg (DFinsupp.single j) (LinearMap.congr_fun (hp j) x)
  | tensor p q hp hq =>
      ext z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x y =>
          rewrite [carrierInputUnit_tmul, affineInputPullback_tmul]
          exact congrArg₂ (TensorProduct.tmul Γ(T'.base, V.1))
            (LinearMap.congr_fun hp x) (LinearMap.congr_fun hq y)
      | add z w hz hw => simp only [map_add, hz, hw]

end SHIGURE.StackQuantities.ResidualInputPullback
