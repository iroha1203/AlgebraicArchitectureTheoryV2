import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedEndpointReadback
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedStateIsoEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedQuotientInterpretations

/-! # Independent fixed endpoint comparisons at arbitrary original theory isomorphisms -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J) {K : Signature.{u}}
  {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
  (hA : HasFixedReduct D names data A) (hB : HasFixedReduct D names data B)

/-- Independently supplied original theory isomorphisms satisfying the
shared-name triangle in the actual theory quotient. -/
abbrev SharedTheoryIso (A B : TotalCategory (D.copyingModels U R).toPseudoFunctor') :=
  {α : A.base ≅ B.base //
    PreservesSharedTheoryTriangle ((D.restrictedTheoryFunctor U.val U.property).map α.hom)
      (names A.base) (names B.base)}

/-- Choose any original theory isomorphism preserving the named shared
primitives and an actual isomorphism of the resulting fixed native models. -/
def FixedEndpointIso : Type (max h (u + 1)) :=
  (α : SharedTheoryIso D names A B) ×
    ((⟨A.fiber, hA⟩ : FixedCopyingModel (names A.base) data) ≅
      fixedQuotientEndpoint (i := (U.property.representative α.val.hom).restrictedInterpretation) α.property (⟨B.fiber, hB⟩ : FixedCopyingModel (names B.base) data))

/-- An original independent endpoint comparison preserves both the shared
primitive vocabulary and the equality-induced carrier identities. -/
def EndpointFixesShared (e : TotalEndpointIso (D.copyingModels U R).toPseudoFunctor' A B) : Prop :=
  PreservesSharedTheoryTriangle ((D.restrictedTheoryFunctor U.val U.property).map e.theoryIso.hom)
    (names A.base) (names B.base) ∧ FixesShared D names e.toHom

/-- Every original chosen-theory endpoint comparison with the shared
conditions is recovered in full by the actual fixed model isomorphism. -/
def fixedEndpointIsoEquiv :
    FixedEndpointIso D names hA hB ≃
      {e : TotalEndpointIso (D.copyingModels U R).toPseudoFunctor' A B //
        EndpointFixesShared D names e} where
  toFun c := by
    let A' : FixedCopyingModel (names A.base) data := ⟨A.fiber, hA⟩
    let B' : FixedCopyingModel (names B.base) data := ⟨B.fiber, hB⟩
    let T' := fixedQuotientEndpoint (i := (U.property.representative c.1.val.hom).restrictedInterpretation) c.1.property B'
    let e := FixedCopyingModel.fixedIsoEquiv A' T' c.2
    exact ⟨⟨c.1.val, e.val⟩, c.1.property,
      (HasSharedIdentity.iff_fixes A' T' e.val.hom).2 e.property⟩
  invFun e := by
    let A' : FixedCopyingModel (names A.base) data := ⟨A.fiber, hA⟩
    let B' : FixedCopyingModel (names B.base) data := ⟨B.fiber, hB⟩
    let T' := fixedQuotientEndpoint (i := (U.property.representative e.val.theoryIso.hom).restrictedInterpretation) e.property.1 B'
    have hfixed := (HasSharedIdentity.iff_fixes A' T' e.val.stateIso.hom).mp e.property.2
    exact ⟨⟨e.val.theoryIso, e.property.1⟩,
      (FixedCopyingModel.fixedIsoEquiv A' T').symm ⟨e.val.stateIso, hfixed⟩⟩
  left_inv c := by
    rcases c with ⟨⟨α, kept⟩, e⟩
    let originalTheory : SharedTheoryIso D names A B := ⟨α, kept⟩
    let A' : FixedCopyingModel (names A.base) data := ⟨A.fiber, hA⟩
    let B' : FixedCopyingModel (names B.base) data := ⟨B.fiber, hB⟩
    let T' := fixedQuotientEndpoint
      (i := (U.property.representative α.hom).restrictedInterpretation) kept B'
    let pack (state : A' ≅ T') : FixedEndpointIso D names hA hB :=
      ⟨originalTheory, state⟩
    change pack _ = pack e
    apply congrArg pack
    apply Iso.ext
    apply FixedCopyingModel.Hom.ext
    rfl
  right_inv c := by
    rcases c with ⟨⟨α, e⟩, _⟩
    apply Subtype.ext
    change TotalEndpointIso.mk α _ = TotalEndpointIso.mk α e
    apply congrArg (TotalEndpointIso.mk α)
    apply Iso.ext
    rfl

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
