import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateColumnsAtShape
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPinValues

/-! # Original marks under context restriction in Theorem 8.6

## Implementation notes

Construction 7.5 preserves the carrier sheaves of the retained declarations.
The ranks in the two presentations are indexed by different sort names,
so compare their whole frame maps by heterogeneous equality until the
common shape and incidence are identified. Parameters always have arity one.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
    (fs : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (ft : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fq : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (es : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (us : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    {T : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

open RealizationFamilies PolynomialCandidateNativePins
local notation "Ds" => selectedSheafDiagram P U trees closed fs ft fq es us D
open PolynomialCandidateIndexedExecution
variable (law : D.OriginalRelations) (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex)
local notation "smallLaw" => selectedSheafRelations P U trees closed fs ft fq es us D law
open PolynomialIndexedOriginalDiagrams
local notation "embed" => columnsAtShape P U trees closed fs ft fq es us D law S same v

/-- Source frame lemma for Theorem 8.6. Support of a shared sort in Construction 7.5 lets the column
embedding reuse its frame at the source vertex. -/
theorem columnsAtShape_sharedSourcePin (p : SharedSourceNames Qctx S same v) :
    HEq (embed _ (independentSharedSourcePin (P := Qctx) same Ds smallLaw v p))
      (independentSharedSourcePin same D law v
        ((contextSharedSourceNamesAtShape P U trees closed fs ft fq es us S same v) p).val) := by
  cases same
  rcases p with ⟨⟨e, atVertex⟩, ⟨⟨s, hs⟩, shared⟩⟩
  subst v
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  rfl

/-- Target frame lemma for Theorem 8.6. Support of the translated shared sort identifies the carrier
on which to compare the two target frames. -/
theorem columnsAtShape_sharedTargetPin (p : SharedTargetNames Qctx S same v) :
    HEq (embed _ (independentSharedTargetPin (P := Qctx) same Ds smallLaw v p))
      (independentSharedTargetPin same D law v
        ((contextSharedTargetNamesAtShape P U trees closed fs ft fq es us S same v) p).val) := by
  cases same
  rcases p with ⟨⟨e, atVertex⟩, ⟨⟨s, hs⟩, shared⟩⟩
  subst v
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  rfl

/-- Fixed mark lemma for Theorem 8.6. Retention of the fixed declarations allows the selected column
to recover the given identification at the common vertex. -/
theorem columnsAtShape_fixedPin (p : FixedNames Qctx S same v) :
    HEq (embed _ (independentFixedPin (P := Qctx) same Ds smallLaw v p))
      (independentFixedPin same D law v
        ((contextFixedNamesAtShape P U trees closed fs ft fq es us S same v) p)) := by
  cases same
  rcases p with ⟨⟨f, atVertex⟩, s⟩
  subst v
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  rfl

/-- Parameter lemma for Theorem 8.6. Retaining the parameter name in Construction 7.5 lets its
section be read directly on the original carrier. -/
theorem columnsAtShape_parameterPin (p : ParameterNames Qctx S same v) :
    embed _ (independentParameterPin (P := Qctx) same Ds smallLaw v p) =
      (independentParameterPin same D law v
        ((contextParameterNamesAtShape P U trees closed fs ft fq es us S same v) p).val) := by
  cases same
  rcases p with ⟨⟨p, hp⟩, atVertex⟩
  subst v
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
