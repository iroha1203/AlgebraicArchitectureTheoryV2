import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualCharts
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAffineGenerators
import Formal.SHIGURE.Part2.StackQuantities.StructureLawTransport

/-! # Restrictions of original affine quantity inputs

Comparisons retain the original written input modules and the actual
sheaf restriction maps before identifying the transported residual ideals.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualComparisons

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct Classical

universe u

section InputUnits

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The scalar-extension unit followed by an actual linear comparison is
semilinear over the original coefficient map. -/
private def tensorUnitSemilinear {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] (f : S ⊗[R] M →ₗ[S] N) : M →ₛₗ[algebraMap R S] N where
  toFun x := f (1 ⊗ₜ[R] x)
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' r x := by
    change f (1 ⊗ₜ[R] (r • x)) = algebraMap R S r • f (1 ⊗ₜ[R] x)
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      f.map_smul (algebraMap R S r) (1 ⊗ₜ[R] x)

variable {A J : Type u} (C : AffineCarriers R A J) (C' : AffineCarriers S A J)
  (h : CarrierIso (C.baseChange S) C')

/-- The original written input is extended and then translated through the
constructed primitive carrier comparison. Its coefficient map is retained. -/
def carrierInputUnit (p : LinearInputType A J) :
    p.interpret C →ₛₗ[algebraMap R S] p.interpret C' :=
  tensorUnitSemilinear ((h.onType p).toLinearMap.comp (p.baseChangeIso C S).hom.hom)

/-- The input comparison has the actual tensor-unit formula used by the
independent primitive-term semantics. -/
theorem carrierInputUnit_apply (p : LinearInputType A J) (x : p.interpret C) :
    carrierInputUnit C C' h p x =
      h.onType p ((p.baseChangeIso C S).hom (1 ⊗ₜ[R] x)) := rfl

/-- A pure original tensor is compared factor by factor. -/
theorem carrierInputUnit_tmul (p q : LinearInputType A J)
    (x : p.interpret C) (y : q.interpret C) :
    carrierInputUnit C C' h (.tensor p q) (x ⊗ₜ[R] y) =
      carrierInputUnit C C' h p x ⊗ₜ[S] carrierInputUnit C C' h q y := rfl

/-- Scalar extension retains each summand of a written small direct sum.
The comparison uses mathlib's actual tensor/direct-sum isomorphism. -/
private theorem inputBaseChange_sum_single {I : Type u}
    (p : I → LinearInputType A J) (i : I) (x : (p i).interpret C) :
    ((LinearInputType.sum I p).baseChangeIso C S).hom (1 ⊗ₜ[R] DFinsupp.single i x) =
      DFinsupp.single i (((p i).baseChangeIso C S).hom (1 ⊗ₜ[R] x)) := by
  change (DFinsupp.mapRange.linearEquiv (fun j => ((p j).baseChangeIso C S).toLinearEquiv))
    (TensorProduct.directSumRight' R S S (fun j => (p j).interpret C)
      (1 ⊗ₜ[R] DFinsupp.single i x)) = _
  rw [TensorProduct.coe_directSumRight']
  change (DFinsupp.mapRange.linearEquiv (fun j => ((p j).baseChangeIso C S).toLinearEquiv))
    (TensorProduct.directSumRight R S (fun j => (p j).interpret C)
      (1 ⊗ₜ[R] DirectSum.lof R I (fun j => (p j).interpret C) i x)) = _
  rw [TensorProduct.directSumRight_tmul_lof]
  change DFinsupp.mapRange (fun j => ((p j).baseChangeIso C S).toLinearEquiv)
    (fun j => map_zero _) (DFinsupp.single i (1 ⊗ₜ[R] x)) = _
  rw [DFinsupp.mapRange_single]
  rfl

/-- The primitive comparison and scalar extension retain the original
small-sum index; they do not re-enumerate the new module elements. -/
theorem carrierInputUnit_single {I : Type u}
    (p : I → LinearInputType A J) (i : I) (x : (p i).interpret C) :
    carrierInputUnit C C' h (.sum I p) (DFinsupp.single i x) =
      DFinsupp.single i (carrierInputUnit C C' h (p i) x) := by
  rw [carrierInputUnit_apply, inputBaseChange_sum_single]
  change DFinsupp.mapRange (fun j => h.onType (p j)) (fun j => map_zero _)
    (DFinsupp.single i (((p i).baseChangeIso C S).hom (1 ⊗ₜ[R] x))) = _
  rw [DFinsupp.mapRange_single]
  rfl

end InputUnits

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}

/-- Principal restriction respects the original coefficient structure
map. The scalar tower is derived from the actual structure-sheaf restriction. -/
theorem affineAlgebra_principalTower (T : CoGrothendieck F) (U : T.base.affineOpens)
    (r : Γ(T.base, U.1)) :
    let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
    IsScalarTower k Γ(T.base, U.1) Γ(T.base, V.1) := by
  let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
  have restriction :
      T.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op =
        T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ≫
          T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op := by
    rw [← Functor.map_comp]
    congr 1
  have coefficient := congrArg CommRingCat.Hom.hom restriction
  let z := (B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  apply IsScalarTower.of_algebraMap_eq'
  change (T.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom.comp z =
    (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.comp
      ((T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom.comp z)
  rw [coefficient]
  rfl


/-- The actual restriction of a sheaf of modules is semilinear over the
original structure-sheaf restriction. -/
private def sectionRestriction {X : Scheme.{u}} (M : X.Modules)
    (U V : X.Opens) (i : V ⟶ U) :
    M.val.obj (op U) →ₛₗ[(X.presheaf.map i.op).hom] M.val.obj (op V) where
  toFun := M.val.map i.op
  map_add' x y := (M.val.map i.op).hom.map_add x y
  map_smul' r x := M.val.map_smul i.op r x

/-- Read the actual sheaf restriction in the original written input
modules. This construction works for every written type and every open
inclusion, with no preservation-of-residuals premise. -/
def affineInputRestriction (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    p.interpret (B.affineCarriers T c U) →ₛₗ[(T.base.presheaf.map i.op).hom]
      p.interpret (B.affineCarriers T c V) :=
  (B.affineTypeEquiv admissible T c V p).symm.toLinearMap.comp
    ((sectionRestriction
      (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
        c.carriers_locallySplit p) U.1 V.1 i).comp
      (B.affineTypeEquiv admissible T c U p).toLinearMap)

/-- The input restriction retains its defining actual section map. -/
theorem affineInputRestriction_affineTypeEquiv (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    (p : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) :
    B.affineTypeEquiv admissible T c V p
      (affineInputRestriction admissible T c U V i p x) =
    (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
      c.carriers_locallySplit p).val.map i.op
        (B.affineTypeEquiv admissible T c U p x) :=
  (B.affineTypeEquiv admissible T c V p).apply_symm_apply _

/-- The original affine inputs have the actual identity restriction. -/
theorem affineInputRestriction_id (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (p : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) :
    affineInputRestriction admissible T c U U (𝟙 U.1) p x = x := by
  apply (B.affineTypeEquiv admissible T c U p).injective
  rw [affineInputRestriction_affineTypeEquiv]
  change (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
    c.carriers_locallySplit p).val.map (𝟙 (op U.1)) _ = _
  exact congrArg (fun f => f (B.affineTypeEquiv admissible T c U p x))
    ((linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
      c.carriers_locallySplit p).val.map_id (op U.1))

/-- The original affine inputs have the actual composite restriction. -/
theorem affineInputRestriction_comp (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V W : T.base.affineOpens) (i : V.1 ⟶ U.1) (j : W.1 ⟶ V.1)
    (p : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) :
    affineInputRestriction admissible T c U W (j ≫ i) p x =
      affineInputRestriction admissible T c V W j p
        (affineInputRestriction admissible T c U V i p x) := by
  apply (B.affineTypeEquiv admissible T c W p).injective
  rw [affineInputRestriction_affineTypeEquiv, affineInputRestriction_affineTypeEquiv,
    affineInputRestriction_affineTypeEquiv]
  exact (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
    c.carriers_locallySplit p).val.map_comp_apply i.op j.op _

/-- Every constructor of the original linear syntax respects the actual
restriction. The proof uses the actual sheaf interpretation of that syntax,
including its cokernel relation maps. -/
theorem affineInputRestriction_linearExpression (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    {p q : LinearInputType B.ModuleSort B.SetSort}
    (e : LinearExpression (k := k) B.ModuleSort B.SetSort B.linearSignature p q) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    ∀ x : p.interpret (B.affineCarriers T c U),
      affineInputRestriction admissible T c U V i q
        (e.eval (B.affineOperations admissible T c U) x) =
      e.eval (B.affineOperations admissible T c V)
        (affineInputRestriction admissible T c U V i p x) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  intro x
  apply (B.affineTypeEquiv admissible T c V q).injective
  rw [affineInputRestriction_affineTypeEquiv]
  have hU : (B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op U.1)
      (B.affineTypeEquiv admissible T c U p x) =
      B.affineTypeEquiv admissible T c U q
        (e.eval (B.affineOperations admissible T c U) x) :=
    LinearMap.congr_fun (B.sheafLinearExpression_affine admissible T c U e) x
  have hV : (B.sheafLinearExpression T c.carriers_locallySplit e).val.app (op V.1)
      (B.affineTypeEquiv admissible T c V p
        (affineInputRestriction admissible T c U V i p x)) =
      B.affineTypeEquiv admissible T c V q
        (e.eval (B.affineOperations admissible T c V)
          (affineInputRestriction admissible T c U V i p x)) :=
    LinearMap.congr_fun (B.sheafLinearExpression_affine admissible T c V e)
      (affineInputRestriction admissible T c U V i p x)
  rw [← hU, ← hV, affineInputRestriction_affineTypeEquiv]
  exact (PresheafOfModules.naturality_apply
    (B.sheafLinearExpression T c.carriers_locallySplit e).val i.op
      (B.affineTypeEquiv admissible T c U p x)).symm

/-- Input restriction retains each original direct-sum summand. -/
theorem affineInputRestriction_single (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    {I : Type u} (p : I → LinearInputType B.ModuleSort B.SetSort)
    (j : I) (x : (p j).interpret (B.affineCarriers T c U)) :
    affineInputRestriction admissible T c U V i (.sum I p) (DFinsupp.single j x) =
      DFinsupp.single j (affineInputRestriction admissible T c U V i (p j) x) := by
  apply (B.affineTypeEquiv admissible T c V (.sum I p)).injective
  rw [affineInputRestriction_affineTypeEquiv, B.affineTypeEquiv_sum_single,
    B.affineTypeEquiv_sum_single, affineInputRestriction_affineTypeEquiv]
  exact (PresheafOfModules.naturality_apply
    (Sigma.ι (fun j => linearTypeSheaf (fun s => (B.moduleCarrier s).module T)
      (B.setCarrier T) c.carriers_locallySplit (p j)) j).val i.op
        (B.affineTypeEquiv admissible T c U (p j) x)).symm

/-- Input restriction retains the original pure tensor factors. -/
theorem affineInputRestriction_tmul (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    (p q : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U))
    (y : q.interpret (B.affineCarriers T c U)) :
    affineInputRestriction admissible T c U V i (.tensor p q)
      (x ⊗ₜ[Γ(T.base, U.1)] y) =
      affineInputRestriction admissible T c U V i p x ⊗ₜ[Γ(T.base, V.1)]
        affineInputRestriction admissible T c U V i q y := by
  apply (B.affineTypeEquiv admissible T c V (.tensor p q)).injective
  rw [affineInputRestriction_affineTypeEquiv, B.affineTypeEquiv_tensor_pure,
    B.affineTypeEquiv_tensor_pure]
  change (tensorModule _ _).val.map i.op (tensorModulePure _ _ (op U.1) _ _) = _
  rw [tensorModulePure_restrict, affineInputRestriction_affineTypeEquiv,
    affineInputRestriction_affineTypeEquiv]

/-- Two actual splittings compare their free label modules through the
same original sheaf. Primitive module carriers themselves stay fixed. -/
def splittingCarrierIso (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    CarrierIso (B.affineCarriers T c U) (B.affineCarriers T c' U) where
  moduleIso _ := LinearEquiv.refl _ _
  setIso j := (B.affineTypeEquiv admissible T c U (.freeSet j)).trans
    (B.affineTypeEquiv admissible T c' U (.freeSet j)).symm

/-- The actual primitive splitting comparison agrees on every original
written linear type, before comparing any Law ideals. -/
theorem splittingCarrierIso_affineTypeEquiv (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (U : T.base.affineOpens) (p : LinearInputType B.ModuleSort B.SetSort) :
    (B.affineTypeEquiv admissible T c' U p).toLinearMap.comp
      ((splittingCarrierIso admissible T c c' U).onType p).toLinearMap =
        (B.affineTypeEquiv admissible T c U p).toLinearMap := by
  induction p with
  | scalar => rfl
  | module s => rfl
  | freeSet j =>
      ext x
      exact (B.affineTypeEquiv admissible T c' U (.freeSet j)).apply_symm_apply _
  | sum I p hp =>
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro x
      have hs : (splittingCarrierIso admissible T c c' U).onType (.sum I p)
          (DFinsupp.single j x) =
          DFinsupp.single j ((splittingCarrierIso admissible T c c' U).onType (p j) x) := by
        change DFinsupp.mapRange (fun j =>
          (splittingCarrierIso admissible T c c' U).onType (p j))
          (fun j => map_zero _) (DFinsupp.single j x) = _
        rw [DFinsupp.mapRange_single]
      change B.affineTypeEquiv admissible T c' U (.sum I p)
        ((splittingCarrierIso admissible T c c' U).onType (.sum I p)
          (DFinsupp.single j x)) =
        B.affineTypeEquiv admissible T c U (.sum I p) (DFinsupp.single j x)
      rw [hs, B.affineTypeEquiv_sum_single, B.affineTypeEquiv_sum_single]
      exact congrArg ((Sigma.ι (fun i => linearTypeSheaf
        (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
          c.carriers_locallySplit (p i)) j).val.app (op U.1))
            (LinearMap.congr_fun (hp j) x)
  | tensor p q hp hq =>
      apply TensorProduct.ext'
      intro x y
      change B.affineTypeEquiv admissible T c' U (.tensor p q)
        (((splittingCarrierIso admissible T c c' U).onType p) x ⊗ₜ[Γ(T.base, U.1)]
          ((splittingCarrierIso admissible T c c' U).onType q) y) =
        B.affineTypeEquiv admissible T c U (.tensor p q) (x ⊗ₜ[Γ(T.base, U.1)] y)
      rw [B.affineTypeEquiv_tensor_pure, B.affineTypeEquiv_tensor_pure]
      exact congrArg₂ (tensorModulePure
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
          c.carriers_locallySplit p)
        (linearTypeSheaf (fun s => (B.moduleCarrier s).module T) (B.setCarrier T)
          c.carriers_locallySplit q) (op U.1))
        (LinearMap.congr_fun hp x) (LinearMap.congr_fun hq y)

/-- The primitive comparison retains each original input's actual section. -/
theorem splittingCarrierIso_onType (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (U : T.base.affineOpens) (p : LinearInputType B.ModuleSort B.SetSort)
    (x : p.interpret (B.affineCarriers T c U)) :
    B.affineTypeEquiv admissible T c' U p
      ((splittingCarrierIso admissible T c c' U).onType p x) =
        B.affineTypeEquiv admissible T c U p x :=
  LinearMap.congr_fun (splittingCarrierIso_affineTypeEquiv admissible T c c' U p) x

/-- The actual splitting comparison preserves all original primitive
linear operations. No operation-preservation certificate is supplied. -/
theorem splittingCarrierIso_preserves (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    (splittingCarrierIso admissible T c c' U).Preserves
      (B.affineOperations admissible T c U) (B.affineOperations admissible T c' U) := by
  intro o
  ext x
  apply (B.affineTypeEquiv admissible T c' U (B.linearSignature.target o)).injective
  change B.affineTypeEquiv admissible T c' U (B.linearSignature.target o)
      ((splittingCarrierIso admissible T c c' U).onType (B.linearSignature.target o)
        ((B.affineTypeEquiv admissible T c U (B.linearSignature.target o)).symm
          ((B.operation T c.carriers_locallySplit o).val.app (op U.1)
            (B.affineTypeEquiv admissible T c U (B.linearSignature.source o) x)))) =
    B.affineTypeEquiv admissible T c' U (B.linearSignature.target o)
      ((B.affineTypeEquiv admissible T c' U (B.linearSignature.target o)).symm
        ((B.operation T c'.carriers_locallySplit o).val.app (op U.1)
          (B.affineTypeEquiv admissible T c' U (B.linearSignature.source o)
            ((splittingCarrierIso admissible T c c' U).onType (B.linearSignature.source o) x))))
  rw [splittingCarrierIso_onType, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, splittingCarrierIso_onType]

variable (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original total quantity modules inherit their restriction from the
constructed actual quantity sheaf. The source is the original quotient module. -/
def affineQuantityRestriction (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    quantityModule (B.affineOperations valid.1 T c U) P.quantities
      →ₛₗ[(T.base.presheaf.map i.op).hom]
        quantityModule (B.affineOperations valid.1 T c V) P.quantities := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  exact (P.quantitySheafAffineEquiv valid atlas hA T c V).symm.toLinearMap.comp
    ((sectionRestriction ((P.quantitySheaf valid atlas hA).module T) U.1 V.1 i).comp
      (P.quantitySheafAffineEquiv valid atlas hA T c U).toLinearMap)

/-- The written quantity restriction is the actual sheaf restriction under
both affine comparisons. -/
theorem affineQuantityRestriction_affineEquiv (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (i : V.1 ⟶ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    ∀ x : quantityModule (B.affineOperations valid.1 T c U) P.quantities,
      P.quantitySheafAffineEquiv valid atlas hA T c V
        (affineQuantityRestriction P valid atlas hA T c U V i x) =
      ((P.quantitySheaf valid atlas hA).module T).val.map i.op
        (P.quantitySheafAffineEquiv valid atlas hA T c U x) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  intro x
  exact (P.quantitySheafAffineEquiv valid atlas hA T c V).apply_symm_apply _

/-- Restricting an original quantity application restricts its original
typed input and then applies that same named quantity. This follows from
the actual cokernel and coproduct squares, not a supplied residual certificate. -/
theorem affineQuantityRestriction_quantityGenerator (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      affineQuantityRestriction P valid atlas hA T c U V i
        (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x) =
      quantityGenerator (B.affineOperations valid.1 T c V) P.quantities q
        (affineInputRestriction valid.1 T c U V i (P.quantities.type q).generators x) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  intro x
  apply (P.quantitySheafAffineEquiv valid atlas hA T c V).injective
  rw [affineQuantityRestriction_affineEquiv, quantitySheafAffineEquiv_quantityGenerator,
    quantitySheafAffineEquiv_quantityGenerator, affineInputRestriction_affineTypeEquiv]
  let D := fun j => originalQuantityTypeSheaf B (P.quantities.type j) T c.carriers_locallySplit
  let π := cokernel.π
    (B.sheafLinearExpression T c.carriers_locallySplit (P.quantities.type q).differential)
  let ι := Sigma.ι D q
  exact (PresheafOfModules.naturality_apply ι.val i.op _).symm.trans
    (congrArg (ι.val.app (op V.1))
      (PresheafOfModules.naturality_apply π.val i.op _).symm)

/-- The constructed comparison of the original quotient modules is exactly
the common actual quantity-module section, for both splittings. -/
theorem splittingCarrierIso_quantityComparison (T : CoGrothendieck F)
    (c c' : CommonSplittingChart B T) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    (P.quantitySheafAffineEquiv valid atlas hA T c' U).toLinearMap.comp
      (quantityComparison (splittingCarrierIso valid.1 T c c' U)
        (B.affineOperations valid.1 T c U) (B.affineOperations valid.1 T c' U)
        (splittingCarrierIso_preserves valid.1 T c c' U) P.quantities).toLinearMap =
      (P.quantitySheafAffineEquiv valid atlas hA T c U).toLinearMap := by
  letI := B.affineAlgebra T U
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (((P.quantities.type q).differential.eval
    (B.affineOperations valid.1 T c U)).range).mkQ_surjective x
  change P.quantitySheafAffineEquiv valid atlas hA T c' U
      (quantityComparison (splittingCarrierIso valid.1 T c c' U)
        (B.affineOperations valid.1 T c U) (B.affineOperations valid.1 T c' U)
        (splittingCarrierIso_preserves valid.1 T c c' U) P.quantities
        (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q y)) =
    P.quantitySheafAffineEquiv valid atlas hA T c U
      (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q y)
  rw [quantityComparison_generator, quantitySheafAffineEquiv_quantityGenerator,
    quantitySheafAffineEquiv_quantityGenerator, splittingCarrierIso_onType]

/-- The transported written coordinate map has the same actual symmetric
algebra coordinate under both original splitting comparisons. -/
theorem splittingCarrierIso_coordinateComparison (T : CoGrothendieck F)
    (c c' : CommonSplittingChart B T) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    (ResidualCharts.writtenCoordinateIso P valid atlas hA T c' U).toAlgHom.comp
      (quantityCoordinateComparison (splittingCarrierIso valid.1 T c c' U)
        (B.affineOperations valid.1 T c U) (B.affineOperations valid.1 T c' U)
        (splittingCarrierIso_preserves valid.1 T c c' U) P.quantities).toAlgHom =
      (ResidualCharts.writtenCoordinateIso P valid atlas hA T c U).toAlgHom := by
  letI := B.affineAlgebra T U
  apply SymmetricAlgebra.algHom_ext
  ext x
  change ResidualCharts.writtenCoordinateIso P valid atlas hA T c' U
      (quantityCoordinateComparison (splittingCarrierIso valid.1 T c c' U)
        (B.affineOperations valid.1 T c U) (B.affineOperations valid.1 T c' U)
        (splittingCarrierIso_preserves valid.1 T c c' U) P.quantities
          (SymmetricAlgebra.ι Γ(T.base, U.1) _ x)) =
    ResidualCharts.writtenCoordinateIso P valid atlas hA T c U
      (SymmetricAlgebra.ι Γ(T.base, U.1) _ x)
  rw [quantityCoordinateComparison_ι, ResidualCharts.writtenCoordinateIso_ι,
    ResidualCharts.writtenCoordinateIso_ι]
  exact congrArg (SymmetricAlgebra.ι Γ(T.base, U.1) _)
    (LinearMap.congr_fun (splittingCarrierIso_quantityComparison P valid atlas hA T c c' U) x)

end SHIGURE.StackQuantities.ResidualComparisons
