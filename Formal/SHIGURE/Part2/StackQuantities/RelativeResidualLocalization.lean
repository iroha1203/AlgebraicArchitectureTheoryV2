import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualTransport
import Formal.SHIGURE.Part2.StackQuantities.PrimitiveComparisons
import Formal.SHIGURE.Part2.StackQuantities.SplitFreeModuleAffineLabels

/-! # Principal restriction of original residual coordinates

Named free inputs are normalized through their actual free-module
sections. Original scalar-extension units are then compared with actual
sheaf restrictions, without choosing bases of primitive module carriers.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualLocalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts ResidualTransport
open scoped TensorProduct Classical
universe u
/-- Package the two existing free-module extensionality lemmas before
specializing to the concrete sheaf-section comparisons. -/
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

/-- An original named free input has its actual free-module section under
the original affine comparison. Labels remain arbitrary. -/
theorem affineTypeEquiv_freeSet_single (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (j : B.SetSort) (x : c.Label j) :
    B.affineTypeEquiv admissible T c U (.freeSet j) (Finsupp.single x 1) =
      (freeFppfSetModuleSplitIso (B.setCarrier T j) (c.carriers_locallySplit j)
        (c.split j)).inv.val.app (op U.1)
          ((SheafOfModules.freeSection (R := T.base.ringCatSheaf) x).val (op U.1)) := by
  change (freeFppfSetModuleSplitIso (B.setCarrier T j) (c.carriers_locallySplit j)
    (c.split j)).inv.val.app (op U.1)
      ((splitFreeModuleAffineSections T.base (c.Label j) U).inv (Finsupp.single x 1)) = _
  rw [splitFreeModuleAffineSections_inv_single]

/-- Restricting a named free input retains that same original label.
This follows from the actual free section and sheaf-map naturality. -/
theorem affineInputRestriction_freeSet_single (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (i : V.1 ⟶ U.1)
    (j : B.SetSort) (x : c.Label j) :
    affineInputRestriction admissible T c U V i (.freeSet j) (Finsupp.single x 1) =
      Finsupp.single x 1 := by
  apply (B.affineTypeEquiv admissible T c V (.freeSet j)).injective
  rw [affineInputRestriction_affineTypeEquiv, affineTypeEquiv_freeSet_single,
    affineTypeEquiv_freeSet_single]
  let e := freeFppfSetModuleSplitIso (B.setCarrier T j) (c.carriers_locallySplit j) (c.split j)
  let s := SheafOfModules.freeSection (R := T.base.ringCatSheaf) x
  exact (PresheafOfModules.naturality_apply e.inv.val i.op (s.val (op U.1))).symm.trans
    (congrArg (e.inv.val.app (op V.1)) (PresheafOfModules.sections_property s i.op))

variable (P : StackQuantityProblem B) (valid : P.Valid)

/-- The old scalar-extension comparison is exactly the actual principal
sheaf restriction on every original written input type. Primitive modules
use their QC restriction maps, not chosen module bases. -/
theorem principalCarrierIso_inputUnit (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (r : Γ(T.base, U.1))
    (p : LinearInputType B.ModuleSort B.SetSort) :
    let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
    carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
        (principalCarrierIso P valid T c U r) p =
      affineInputRestriction valid.1 T c U V (homOfLE (T.base.basicOpen_le r)) p := by
  let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
  change carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
      (principalCarrierIso P valid T c U r) p =
    affineInputRestriction valid.1 T c U V (homOfLE (T.base.basicOpen_le r)) p
  induction p with
  | scalar =>
      apply LinearMap.ext
      intro x
      change (algebraMap Γ(T.base, U.1) Γ(T.base, V.1) x) * 1 =
        (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom x
      exact mul_one _
  | module s =>
      ext x
      exact principalCarrierIso_module_unit P valid T c U r s x
  | freeSet j =>
      apply finsuppSemilinear_ext_one
      intro x
      have hf : carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
          (principalCarrierIso P valid T c U r) (.freeSet j) (Finsupp.single x 1) =
          Finsupp.single x 1 := by
        change Copying.copyBaseChangeLinear Γ(T.base, V.1) (c.Label j)
          (1 ⊗ₜ[Γ(T.base, U.1)] Finsupp.single x 1) = Finsupp.single x 1
        exact Copying.copyBaseChangeLinear_one_tmul_stateBasis Γ(T.base, V.1) x
      exact hf.trans (affineInputRestriction_freeSet_single valid.1 T c U V
        (homOfLE (T.base.basicOpen_le r)) j x).symm
  | sum I p hp =>
      apply LinearMap.toAddMonoidHom_injective
      apply DFinsupp.addHom_ext
      intro j x
      change carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
          (principalCarrierIso P valid T c U r) (.sum I p) (DFinsupp.single j x) =
        affineInputRestriction valid.1 T c U V (homOfLE (T.base.basicOpen_le r))
          (.sum I p) (DFinsupp.single j x)
      rw [carrierInputUnit_single, affineInputRestriction_single]
      exact congrArg (DFinsupp.single j) (LinearMap.congr_fun (hp j) x)
  | tensor p q hp hq =>
      ext z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x y =>
          rw [carrierInputUnit_tmul, affineInputRestriction_tmul]
          exact congrArg₂ (TensorProduct.tmul Γ(T.base, V.1))
            (LinearMap.congr_fun hp x) (LinearMap.congr_fun hq y)
      | add z w hz hw => simp only [map_add, hz, hw]

/-- Principal restriction preserves the original primitive operations.
Existing scalar-extension unit APIs extend the actual sheaf naturality
from original inputs to the full base-changed modules. -/
theorem principalCarrierIso_preserves (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (r : Γ(T.base, U.1)) :
    let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
    (principalCarrierIso P valid T c U r).Preserves
      ((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1))
      (B.affineOperations valid.1 T c V) := by
  let V : T.base.affineOpens := ⟨T.base.basicOpen r, U.property.basicOpen r⟩
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE (T.base.basicOpen_le r)).op).hom.toAlgebra
  change (principalCarrierIso P valid T c U r).Preserves
    ((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1))
    (B.affineOperations valid.1 T c V)
  intro o
  apply (B.linearSignature.source o).extensionUnit_ext (B.affineCarriers T c U) Γ(T.base, V.1)
  intro x
  change (principalCarrierIso P valid T c U r).onType (B.linearSignature.target o)
      (((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1)).map o
        ((B.linearSignature.source o).extensionUnit (B.affineCarriers T c U) Γ(T.base, V.1) x)) =
    (B.affineOperations valid.1 T c V).map o
      ((principalCarrierIso P valid T c U r).onType (B.linearSignature.source o)
        ((B.linearSignature.source o).extensionUnit (B.affineCarriers T c U) Γ(T.base, V.1) x))
  rw [PrimitiveLinearInterpretation.baseChange_map_extensionUnit]
  change carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
      (principalCarrierIso P valid T c U r) (B.linearSignature.target o)
        ((B.affineOperations valid.1 T c U).map o x) =
    (B.affineOperations valid.1 T c V).map o
      (carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
        (principalCarrierIso P valid T c U r) (B.linearSignature.source o) x)
  rw [principalCarrierIso_inputUnit, principalCarrierIso_inputUnit]
  exact affineInputRestriction_linearExpression valid.1 T c U V
    (homOfLE (T.base.basicOpen_le r)) (.primitive o) x

end SHIGURE.StackQuantities.ResidualLocalization
