import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLocalization
import Formal.SHIGURE.Part2.Schemes.AffineRestrictionSections

/-! # Actual original carriers under every affine open restriction

Primitive modules use their quasi-coherent scalar-extension comparison;
original set labels are retained, and all written linear types commute
with the actual sheaf restriction.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualAffineRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts ResidualLocalization
open scoped TensorProduct Classical
universe u

/-- Semilinear maps from a free coefficient module are equal when they agree
on every unit basis vector. -/
private theorem finsuppSemilinear_ext_one {R S : Type u} [CommRing R] [CommRing S]
    {ρ : R →+* S} {X N : Type u} [AddCommGroup N] [Module S N]
    (f g : (X →₀ R) →ₛₗ[ρ] N)
    (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  exact h x

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)

/-- The actual coefficient tower is induced by the original structure map. -/
theorem affineAlgebra_restrictionTower (T : CoGrothendieck F) (U V : T.base.affineOpens)
    (inside : V.1 ≤ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    IsScalarTower k Γ(T.base, U.1) Γ(T.base, V.1) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  have restriction :
      T.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op =
        T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ≫
          T.base.presheaf.map (homOfLE inside).op := by
    rw [← Functor.map_comp]
    congr 1
  have coefficient := congrArg CommRingCat.Hom.hom restriction
  let z := (B.baseMap T).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  apply IsScalarTower.of_algebraMap_eq'
  change (T.base.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom.comp z =
    (T.base.presheaf.map (homOfLE inside).op).hom.comp
      ((T.base.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom.comp z)
  rw [coefficient]
  rfl


/-- Primitive module restrictions are the actual scalar extensions.
No basis is chosen; the original label sets remain unchanged. -/
def affineRestrictionCarrierIso (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    CarrierIso ((B.affineCarriers T c U).baseChange Γ(T.base, V.1))
      (B.affineCarriers T c V) := by
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  exact {
    moduleIso := fun s => affineRestrictionSectionsEquiv ((B.moduleCarrier s).module T)
      ((valid.1.1 s).1 T) U V inside
    setIso := fun _ => LinearEquiv.refl Γ(T.base, V.1) _ }

/-- The primitive-module scalar-extension comparison sends `1` tensored with
a section to its actual sheaf restriction on the smaller affine open. -/
theorem affineRestrictionCarrierIso_module_unit (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1)
    (s : B.ModuleSort) (x : ((B.moduleCarrier s).module T).val.obj (op U.1)) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (affineRestrictionCarrierIso P valid T c U V inside).moduleIso s
        (1 ⊗ₜ[Γ(T.base, U.1)] x) =
      (((B.moduleCarrier s).module T).val.map (homOfLE inside).op) x :=
  affineRestrictionSectionsEquiv_unit ((B.moduleCarrier s).module T)
    ((valid.1.1 s).1 T) U V inside x

/-- The old scalar-extension comparison is exactly the actual affine
sheaf restriction on every original written input type. Primitive modules
use their QC restriction maps, not chosen module bases. -/
theorem affineRestrictionCarrierIso_inputUnit (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1)
    (p : LinearInputType B.ModuleSort B.SetSort) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
        (affineRestrictionCarrierIso P valid T c U V inside) p =
      affineInputRestriction valid.1 T c U V (homOfLE inside) p := by
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
      (affineRestrictionCarrierIso P valid T c U V inside) p =
    affineInputRestriction valid.1 T c U V (homOfLE inside) p
  induction p with
  | scalar =>
      apply LinearMap.ext
      intro x
      change (algebraMap Γ(T.base, U.1) Γ(T.base, V.1) x) * 1 =
        (T.base.presheaf.map (homOfLE inside).op).hom x
      exact mul_one _
  | module s =>
      ext x
      exact affineRestrictionCarrierIso_module_unit P valid T c U V inside s x
  | freeSet j =>
      apply finsuppSemilinear_ext_one
      intro x
      have hf : carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
          (affineRestrictionCarrierIso P valid T c U V inside) (.freeSet j) (Finsupp.single x 1) =
          Finsupp.single x 1 := by
        change Copying.copyBaseChangeLinear Γ(T.base, V.1) (c.Label j)
          (1 ⊗ₜ[Γ(T.base, U.1)] Finsupp.single x 1) = Finsupp.single x 1
        exact Copying.copyBaseChangeLinear_one_tmul_stateBasis Γ(T.base, V.1) x
      exact hf.trans (affineInputRestriction_freeSet_single valid.1 T c U V
        (homOfLE inside) j x).symm
  | sum I p hp =>
      apply LinearMap.toAddMonoidHom_injective
      apply DFinsupp.addHom_ext
      intro j x
      change carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
          (affineRestrictionCarrierIso P valid T c U V inside) (.sum I p) (DFinsupp.single j x) =
        affineInputRestriction valid.1 T c U V (homOfLE inside)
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

/-- Affine restriction preserves the original primitive operations.
Existing scalar-extension unit APIs extend the actual sheaf naturality
from original inputs to the full base-changed modules. -/
theorem affineRestrictionCarrierIso_preserves (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (affineRestrictionCarrierIso P valid T c U V inside).Preserves
      ((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1))
      (B.affineOperations valid.1 T c V) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change (affineRestrictionCarrierIso P valid T c U V inside).Preserves
    ((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1))
    (B.affineOperations valid.1 T c V)
  intro o
  apply (B.linearSignature.source o).extensionUnit_ext (B.affineCarriers T c U) Γ(T.base, V.1)
  intro x
  change (affineRestrictionCarrierIso P valid T c U V inside).onType (B.linearSignature.target o)
      (((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1)).map o
        ((B.linearSignature.source o).extensionUnit (B.affineCarriers T c U) Γ(T.base, V.1) x)) =
    (B.affineOperations valid.1 T c V).map o
      ((affineRestrictionCarrierIso P valid T c U V inside).onType (B.linearSignature.source o)
        ((B.linearSignature.source o).extensionUnit (B.affineCarriers T c U) Γ(T.base, V.1) x))
  rw [PrimitiveLinearInterpretation.baseChange_map_extensionUnit]
  change carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
      (affineRestrictionCarrierIso P valid T c U V inside) (B.linearSignature.target o)
        ((B.affineOperations valid.1 T c U).map o x) =
    (B.affineOperations valid.1 T c V).map o
      (carrierInputUnit (B.affineCarriers T c U) (B.affineCarriers T c V)
        (affineRestrictionCarrierIso P valid T c U V inside) (B.linearSignature.source o) x)
  rw [affineRestrictionCarrierIso_inputUnit, affineRestrictionCarrierIso_inputUnit]
  exact affineInputRestriction_linearExpression valid.1 T c U V
    (homOfLE inside) (.primitive o) x

end SHIGURE.StackQuantities.ResidualAffineRestriction
