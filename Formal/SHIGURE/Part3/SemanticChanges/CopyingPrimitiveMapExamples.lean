import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMapExamples
import Formal.SHIGURE.Part2.Recovery.Models

/-! # Independent copying endpoints and a noninjective primitive arrow

The original two-sort Part I models choose their relation and partial domain
independently. Constant realization supplies genuine copying sheaf models over
Spec ℤ. State collapse fixes the value sort, whereas identity carrier maps fail
when the source partial domain is larger than the target domain.

## Implementation notes

The existing constant realization and identity interpretation comparison are
used directly. Reading a putative sheaf arrow back at a base point reduces the
negative example to the original native partial-domain preservation equation.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.CopyingPrimitiveExamples
open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
open PrimitiveComparisonExamples

/-- The nonempty affine base used for the concrete state-section tests. -/
abbrev base := Spec (CommRingCat.of ℤ)

/-- Independent native endpoint models, realized as actual copying sheaves. -/
def endpoint (relations domains : Bool) : CopyingTheory.Models theory base :=
  (constantCopyingModelFunctor theory ℤ).obj (model relations domains)

/-- State collapse preserves the distinguished value sort literally. -/
def collapse : ∀ _ : Bool, Bool → Bool
  | false => fun _ => false
  | true => id

/-- The native Part I structure arrow for the positive sheaf example. -/
def nativeCollapse : StructureMap (realization true true) (realization false false) where
  onSort := collapse
  total_comm _ _ := rfl
  relation_mem _ _ _ := Or.inr rfl
  partial_mem _ _ _ := Or.inr rfl
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- Carrier readout of equality transport in the actual copying model category. -/
private theorem eqToHom_onSort {T : Theory} {X : Scheme} {A B : CopyingTheory.Models T X}
    (e : A = B) (s) :
    (eqToHom e).hom.onSort s = eqToHom (congrArg (fun M => M.obj.carrier s) e) := by
  cases e
  rfl

/-- The public identity-pullback theorem identifies the entire target model. -/
theorem identityTarget (B : CopyingTheory.Models theory base) :
    (CopyingTheory.pullback (Interpretation.identity theory) base).obj B = B :=
  congrArg (fun F : CopyingTheory.Models theory base ⥤ CopyingTheory.Models theory base =>
    F.obj B) (CopyingTheory.pullback_identity base)

/-- The original noninjective map supplies a genuine raw primitive comparison. -/
def positive : CopyingTheory.PrimitiveModelMap (Interpretation.identity theory)
    (endpoint true true) (endpoint false false) :=
  CopyingTheory.PrimitiveModelMap.ofModelHom
    ((ObjectProperty.homMk (constantStructureMap base nativeCollapse) :
      endpoint true true ⟶ endpoint false false) ≫ eqToHom (identityTarget (endpoint false false)).symm)

/-- Every carrier arrow in the positive example is exactly the native state map. -/
@[simp] theorem positive_onSort (s : Bool) :
    positive.val s = constantCarrierMap base (collapse s) := by
  change (constantStructureMap base nativeCollapse).onSort s ≫
    (eqToHom (identityTarget (endpoint false false)).symm).hom.onSort s = _
  simp only [eqToHom_onSort, eqToHom_refl]
  rfl

/-- The concrete noninjective state map keeps the fixed value component unchanged. -/
theorem positive_fixes_value : positive.val true = 𝟙 _ := by
  rw [positive_onSort]
  rfl

/-- The state collapse on actual native sections identifies two distinct states. -/
theorem positive_state_not_injective :
    ¬ Function.Injective ((positive.val false).val.app (op (Over.mk (𝟙 base)))) := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro hinj
  have q : nativeState base (Over.mk (𝟙 base)) false =
      nativeState base (Over.mk (𝟙 base)) true := hinj (by rw [positive_onSort]; rfl)
  have e := congrArg (fun a : LocallyConstant base Bool => a (Classical.choice inferInstance)) q
  change false = true at e
  cases e

/-- Independent lawful endpoints do not make identity maps preserve partial domains. -/
theorem identity_domain_fails :
    ¬ CopyingTheory.TranslatedPreserves (Interpretation.identity theory)
      (endpoint false true) (endpoint false false)
      (fun _s => constantCarrierMap base (id : Bool → Bool)) := by
  letI : Nonempty base := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  intro preserves
  let f : endpoint false true ⟶ endpoint false false :=
    preserves.toModelHom ≫ eqToHom (identityTarget (endpoint false false))
  have hf (s : Bool) : f.hom.onSort s = constantCarrierMap base (id : Bool → Bool) := by
    change constantCarrierMap base (id : Bool → Bool) ≫
      (eqToHom (identityTarget (endpoint false false))).hom.onSort s = _
    simp only [eqToHom_onSort, eqToHom_refl]
    exact CategoryTheory.Category.comp_id _
  let r := readConstantStructureMap f.hom
  have hr (s : Bool) : r.onSort s = id := by
    change readConstantCarrierMap (f.hom.onSort s) = id
    rw [hf]
    rfl
  have hd := r.partial_mem () (input true false) (Or.inl rfl)
  change false = true ∨ r.onSort false true = false at hd
  rw [hr] at hd
  simp at hd

end SHIGURE.SemanticChanges.CopyingPrimitiveExamples
