import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramCompletion
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveTensorDiagramExamples

/-! # Actual shared-fixed, copying and tensor fixed-theory completions

The same original primitive H and independently supplied native A/B generate
nonstrict fixed completions. The shared-fixed example retains its nonempty
fixed Bool sort and proper partial domain. Copying uses the original sheaf
collapse and a native Boolean swap. Tensor keeps the designated constant one
while negating the other rational line. All three use the existing actual
model categories and the complete primitive-Hom classifiers.
-/

universe c hc r j hj k hk u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges

section ParallelFixture
variable {C : Type c} [Category.{hc} C] (Raw : C → C → Type r)
  (hom : ∀ A B, Raw A B ≃ (A ⟶ B)) {A B : C} (H : Raw A B) (a : A ≅ A) (b : B ≅ B)

/-- The original native fixed diagram generated from its full primitive H. -/
def nativeFixedParallelDiagram : WalkingParallelPair ⥤ C := parallelPair (hom _ _ H) (hom _ _ H)

/-- The same ordinary H transported by the two independent original invertible endpoint maps. -/
def nativeFixedParallelChangedEdge : A ⟶ B := a.hom ≫ hom _ _ H ≫ b.inv

/-- A source diagram is generated internally from the original transported H, without a completed diagram input. -/
def nativeFixedParallelChangedDiagram : WalkingParallelPair ⥤ C :=
  parallelPair (nativeFixedParallelChangedEdge Raw hom H a b) (nativeFixedParallelChangedEdge Raw hom H a b)

/-- The independent original A/B give the entire nonstrict native fixed identification. -/
def nativeFixedParallelAlpha : nativeFixedParallelChangedDiagram Raw hom H a b ≅
    nativeFixedParallelDiagram Raw hom H :=
  parallelPairIso _ _ _ _ a b
    (by simp only [nativeFixedParallelChangedEdge, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by simp only [nativeFixedParallelChangedEdge, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Read the internally generated actual nonstrict completion into original raw data and its separate Laws. -/
def nativeFixedParallelPacket : NativePrimitiveFixedCompletion (C := C) Raw hom (𝟭 WalkingParallelPair)
    (nativeFixedParallelDiagram Raw hom H) :=
  readNativePrimitiveFixedCompletion Raw hom _ _
    (diagramCompletionObj _ _ (nativeFixedParallelChangedDiagram Raw hom H a b)
      (Functor.leftUnitor _ ≪≫ nativeFixedParallelAlpha Raw hom H a b))

/-- The strict fixed diagram supplies the independent original target packet. -/
def nativeFixedParallelTarget : NativePrimitiveFixedCompletion (C := C) Raw hom (𝟭 WalkingParallelPair)
    (nativeFixedParallelDiagram Raw hom H) :=
  readNativePrimitiveFixedCompletion Raw hom _ _
    (diagramCompletionObj _ _ (nativeFixedParallelDiagram Raw hom H) (Functor.leftUnitor _))

/-- The independent original endpoint maps and all their primitive edge/fixed equations give an actual raw comparison. -/
def nativeFixedParallelComparison : NativePrimitiveFixedCompletion.Comparison
    (nativeFixedParallelPacket Raw hom H a b) (nativeFixedParallelTarget Raw hom H) where
  vertexIso i := (nativeFixedParallelAlpha Raw hom H a b).app i
  edge f := by
    change hom _ _ ((hom _ _).symm ((nativeFixedParallelChangedDiagram Raw hom H a b).map f)) ≫
        ((nativeFixedParallelAlpha Raw hom H a b).app _).hom =
      ((nativeFixedParallelAlpha Raw hom H a b).app _).hom ≫
        hom _ _ ((hom _ _).symm ((nativeFixedParallelDiagram Raw hom H).map f))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (nativeFixedParallelAlpha Raw hom H a b).hom.naturality f
  fixed q := by
    change ((nativeFixedParallelAlpha Raw hom H a b).app q).hom ≫ 𝟙 _ =
      𝟙 _ ≫ ((nativeFixedParallelAlpha Raw hom H a b).app q).hom
    rw [Category.comp_id, Category.id_comp]

end ParallelFixture

namespace NativeFixedTensorGate
open PrimitiveTensorDiagramExamples TensorTheory.PredicateExamples

/-- The actual prescribed fixed model diagram for the first native fixed-theory gate. -/
def fixedDiagram : Discrete PUnit ⥤ SHIGURE.SemanticChanges.TensorTheory.Models theory scalars :=
  (Functor.const (Discrete PUnit)).obj rationalModel

/-- Reading the legitimate actual native completion gives a positive original raw packet and its separate Laws. -/
def positive : TensorFixedNativeCompletion ℚ scalars theory (𝟭 (Discrete PUnit)) fixedDiagram :=
  readNativePrimitiveFixedCompletion _ (tensorFixedNativeHomEquiv ℚ scalars theory) _ _
    (diagramCompletionObj _ _ fixedDiagram (Functor.leftUnitor fixedDiagram))

/-- The independently supplied nonidentity collapse is legal primitive data even at a proposed identity edge. -/
def wrongIdentity : TensorFixedNativeData ℚ scalars theory (𝟭 (Discrete PUnit)) fixedDiagram where
  vertex _ := rationalModel
  edge _ := collapseMaps
  fixedIso _ := Iso.refl _

/-- The full original native identity equation rejects that collapse on the original rational point one. -/
theorem wrongIdentity_not_laws : ¬ wrongIdentity.Laws (tensorFixedNativeHomEquiv ℚ scalars theory) := by
  intro law
  have h := congrArg (fun H : rationalModel ⟶ rationalModel => H.hom.onSort true (1 : ℚ))
    (law.identity (Discrete.mk PUnit.unit))
  exact zero_ne_one (show (0 : ℚ) = 1 from h)

/-- The positive reader supplies the complete original identity, composition and fixed naturality properties. -/
theorem positive_laws : positive.val.Laws (tensorFixedNativeHomEquiv ℚ scalars theory) := positive.property

end NativeFixedTensorGate

namespace NativeFixedSharedExamples
open LiteralMixedPartialExamples

/-- The original proper-domain model has an original auxiliary-state flip while the shared Bool sort is unchanged. -/
def flipCarrier : ∀ s, sourceCarrier s → sourceCarrier s
  | false => id
  | true => fun x => (x.1, !x.2)

/-- The original primitive equations, including partial values and the observation, hold before constructing a fixed-model Hom. -/
def flipStructure : StructureMap sourceStructure sourceStructure where
  onSort := flipCarrier
  total_comm f xs := by cases f <;> rfl
  relation_mem _ _ h := h
  partial_mem _ _ h := h
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- The same primitive map fixes the entire prescribed nonempty fixed sort. -/
def flipHom : FixedModel.Hom LiteralMixedPartialExamples.source LiteralMixedPartialExamples.source :=
  FixedModel.Hom.mk (A := LiteralMixedPartialExamples.source) (B := LiteralMixedPartialExamples.source)
    (ObjectProperty.homMk flipStructure) (by
    intro s x
    change x = cast ((LiteralMixedPartialExamples.source.carrier_eq s).trans
      (LiteralMixedPartialExamples.source.carrier_eq s).symm) x
    simp only [cast_eq])

/-- The independent original auxiliary-state maps are inverse native fixed-model isomorphisms. -/
def flipIso : LiteralMixedPartialExamples.source ≅ LiteralMixedPartialExamples.source where
  hom := flipHom
  inv := flipHom
  hom_inv_id := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    change flipCarrier s (flipCarrier s x) = x
    cases s <;> simp [flipCarrier]
  inv_hom_id := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    change flipCarrier s (flipCarrier s x) = x
    cases s <;> simp [flipCarrier]

/-- The fixed A component really changes the original auxiliary bit. -/
theorem flip_on_state : (FixedModel.Hom.modelHom flipHom).hom.onSort true (false, false) = (false, true) := rfl

/-- The same A component keeps the original shared prescribed Bool carrier literally fixed. -/
theorem flip_on_fixed (x : Bool) : (FixedModel.Hom.modelHom flipHom).hom.onSort false x = x := rfl

/-- The independent original target of the main proper-domain projection, in the same fixed-theory native category. -/
abbrev targetModel := (ClosedFixedTheory.pullback NameOnlyBasicExamples.fixedData LiteralMixedLawExamples.arrow).obj
  (LiteralMixedPartialExamples.target true false id)

/-- The original native projection is read through the full fixed-theory primitive classifier, preserving the shared-sort identities. -/
def originalH :=
  (closedFixedNativeHomEquiv NameOnlyBasicExamples.fixedData endpointTheory LiteralMixedPartialExamples.source targetModel).symm
    LiteralMixedFixedHomExamples.projectionHom

/-- The primitive fixed completion keeps the proper domain, noninvertible H and nonidentity fixed A. -/
def packet := nativeFixedParallelPacket (C := endpointTheory.fixedModels NameOnlyBasicExamples.fixedData) _ (closedFixedNativeHomEquiv NameOnlyBasicExamples.fixedData endpointTheory)
  originalH flipIso (Iso.refl targetModel)

/-- The full original native fixed comparison is recovered in both directions by the actual Hom classifier. -/
theorem comparison_recovery :
    let c := nativeFixedParallelComparison (C := endpointTheory.fixedModels NameOnlyBasicExamples.fixedData) _ (closedFixedNativeHomEquiv NameOnlyBasicExamples.fixedData endpointTheory)
      originalH flipIso (Iso.refl targetModel)
    (NativePrimitiveFixedCompletion.Comparison.homEquiv _ _).symm
      ((NativePrimitiveFixedCompletion.Comparison.homEquiv _ _) c) = c :=
  (NativePrimitiveFixedCompletion.Comparison.homEquiv _ _).symm_apply_apply _

/-- The very same original projection remains noninvertible in the fixed-theory native category. -/
theorem originalH_noninvertible : ¬ IsIso LiteralMixedFixedHomExamples.projectionHom :=
  LiteralMixedFixedHomExamples.projection_not_isIso

/-- The original primitive negative example still rejects the independent target with empty partial domain. -/
theorem wrong_domain_rejected :
    ¬ ∃ h : StructureMap sourceStructure (targetStructure false false id), h.onSort = projection :=
  empty_domain_rejects_projection

end NativeFixedSharedExamples

namespace NativeFixedCopyingExamples
open CopyingPrimitiveExamples

/-- The existing native Boolean swap becomes a genuine copying model isomorphism on the original affine scheme. -/
def sourceIso : endpoint true true ≅ endpoint true true :=
  (SHIGURE.Copying.constantCopyingModelFunctor PrimitiveComparisonExamples.theory ℤ).mapIso PrimitiveGroupoidExamples.swap

/-- The fixed copying diagram uses the original noninjective primitive sheaf H and its nonidentity fixed endpoint comparison. -/
def packet := nativeFixedParallelPacket (C := CopyingTheory.Models PrimitiveComparisonExamples.theory base) _ (copyingFixedNativeHomEquiv base PrimitiveComparisonExamples.theory)
  positive sourceIso (Iso.refl (endpoint false false))

/-- Its fixed source component is the actual copied Boolean negation on the original state sections. -/
theorem sourceIso_state : sourceIso.hom.hom.onSort false =
    SHIGURE.Copying.constantCarrierMap base Bool.not := rfl

/-- Every original native comparison of this nonstrict fixed copying example is recovered whole. -/
theorem comparison_recovery :
    let c := nativeFixedParallelComparison (C := CopyingTheory.Models PrimitiveComparisonExamples.theory base) _ (copyingFixedNativeHomEquiv base PrimitiveComparisonExamples.theory)
      positive sourceIso (Iso.refl (endpoint false false))
    (NativePrimitiveFixedCompletion.Comparison.homEquiv _ _).symm
      ((NativePrimitiveFixedCompletion.Comparison.homEquiv _ _) c) = c :=
  (NativePrimitiveFixedCompletion.Comparison.homEquiv _ _).symm_apply_apply _

/-- The original noninjective sheaf state map is retained by the fixed-theory example. -/
theorem originalH_noninjective :
    ¬ Function.Injective ((positive.val false).val.app (Opposite.op (Over.mk (𝟙 base)))) :=
  positive_state_not_injective

/-- The original independent domain mismatch still rejects identity primitive maps. -/
theorem wrong_domain_rejected :
    ¬ CopyingTheory.TranslatedPreserves (Interpretation.identity PrimitiveComparisonExamples.theory)
      (endpoint false true) (endpoint false false)
      (fun _ => SHIGURE.Copying.constantCarrierMap base (id : Bool → Bool)) := identity_domain_fails

end NativeFixedCopyingExamples

namespace NativeFixedTensorExamples
open PrimitiveTensorDiagramExamples TensorTheory.PredicateExamples

/-- The designated constant sort is fixed, while the other original rational line is negated. -/
def flipMaps : TensorStructure.Hom rationalModel.obj rationalModel.obj where
  onSort
    | false => LinearMap.id
    | true => -LinearMap.id
  preservesTotal f xs := by cases f; rfl
  preservesQuantity q := nomatch q

/-- Both original linear directions preserve every primitive and every named Law of the existing native tensor model. -/
def flipIso : rationalModel ≅ rationalModel where
  hom := ObjectProperty.homMk flipMaps
  inv := ObjectProperty.homMk flipMaps
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply TensorStructure.Hom.ext
    funext s
    apply LinearMap.ext
    intro x
    change flipMaps.onSort s (flipMaps.onSort s x) = x
    cases s <;> simp [flipMaps]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply TensorStructure.Hom.ext
    funext s
    apply LinearMap.ext
    intro x
    change flipMaps.onSort s (flipMaps.onSort s x) = x
    cases s <;> simp [flipMaps]

/-- The fixed tensor A is not the identity: its other original rational state one becomes minus one. -/
theorem flip_on_state : flipIso.hom.hom.onSort true
    (show ↥(rationalModel.obj.carrier true) from (1 : ℚ)) =
    (show ↥(rationalModel.obj.carrier true) from (-1 : ℚ)) := rfl

/-- The designated original constant remains fixed under the same endpoint isomorphism. -/
theorem flip_on_designated : flipIso.hom.hom.onSort false
    (show ↥(rationalModel.obj.carrier false) from (1 : ℚ)) =
    (show ↥(rationalModel.obj.carrier false) from (1 : ℚ)) := rfl

/-- The actual fixed tensor completion retains the original noninvertible collapse and the nonidentity fixed α. -/
def packet := nativeFixedParallelPacket (C := SHIGURE.SemanticChanges.TensorTheory.Models theory scalars) _ (tensorFixedNativeHomEquiv ℚ scalars theory)
  collapseMaps flipIso (Iso.refl rationalModel)

/-- Every original tensor native comparison is restored with every whole linear component and its fixed equation. -/
theorem comparison_recovery :
    let c := nativeFixedParallelComparison (C := SHIGURE.SemanticChanges.TensorTheory.Models theory scalars) _ (tensorFixedNativeHomEquiv ℚ scalars theory)
      collapseMaps flipIso (Iso.refl rationalModel)
    (NativePrimitiveFixedCompletion.Comparison.homEquiv _ _).symm
      ((NativePrimitiveFixedCompletion.Comparison.homEquiv _ _) c) = c :=
  (NativePrimitiveFixedCompletion.Comparison.homEquiv _ _).symm_apply_apply _

/-- The native fixed example still contains the same noninjective original H. -/
theorem originalH_noninjective : ¬ Function.Injective (collapseHom.hom.onSort true) := collapse_not_injective

/-- The designated primitive equation itself rejects an H that kills its original value one. -/
theorem wrong_primitive_rejected :
    ¬ ∃ h : TensorStructure.Hom rationalModel.obj rationalModel.obj, h.onSort false = 0 := wrong_H_not_preserving

end NativeFixedTensorExamples
end SHIGURE.ConstrainedChanges
