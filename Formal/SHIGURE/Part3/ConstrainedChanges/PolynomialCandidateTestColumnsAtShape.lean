import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateColumnsAtShape

/-! # The retained columns in a local test

## Implementation notes

The common shape only transports the sort labels. On the
actual vertex, inclusion keeps precisely the same module map.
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
    {T V : Over (Spec (.of k))} (D : IndependentMarkedDiagram P T)

local notation "Qctx" => supportedDiagramSpec P U trees closed fs ft fq es us

open RealizationFamilies PolynomialCandidateNativePins
local notation "Ds" => selectedSheafDiagram P U trees closed fs ft fq es us D
open PolynomialCandidateIndexedExecution
variable (law : D.OriginalRelations) (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex)
local notation "smallLaw" => selectedSheafRelations P U trees closed fs ft fq es us D law
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "inc" => columnsAtShape P U trees closed fs ft fq es us D law S same v
local notation "vertex" => CategoryTheory.Functor.obj
  (independentDiagramAtShape (P := Qctx) same Ds smallLaw) w

/-- Theorem 8.6. Reading retained columns of Construction 7.5 is
natural in their source module at every common vertex. -/
theorem columnsAtShape_pre {L M : T.left.Modules} (a : L ⟶ M) (p : Points M vertex) :
    inc L (preColumn a p) = preColumn a (inc M p) := by
  cases same
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  rfl

variable {Y : Scheme.{u}} (q : Y ⟶ T.left) (N : Y.Modules)

/-- Theorem 8.6. Pulling the chosen subfamily of Definition 8.5 to
any chart reads the same labelled point of the original diagram. -/
theorem selectedNativeColumn_test (z₀ : P.shape.Vertex) (s : Selected.SortName (U z₀))
    (x : N ⟶ (Scheme.Modules.pullback q).obj ((D.model z₀).str.carrier s.val)) :
    testColumns q (selectedNativeColumn U D z₀) N ⟨s,x⟩ = ⟨s.val,x⟩ := by
  change (⟨s.val, x ≫ (Scheme.Modules.pullback q).map (𝟙 _)⟩ :
    Points N ((nativePolynomialPullback q).obj (D.originalVertex z₀))) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Theorem 8.6. Local columns still detect equality in a supported
restriction, without requiring any flatness of the test. -/
theorem columnsAtShape_test_injective :
    Function.Injective (testColumns q (fun M => inc M) N) := by
  cases same
  simp only [columnsAtShape, presentNativeColumns, eqToHom_refl, PolynomialCandidateNativePins.map_id,
    Function.id_comp, Function.comp_id]
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  rw [selectedNativeColumn_test, selectedNativeColumn_test] at h
  obtain ⟨st, xy⟩ := Sigma.mk.inj h
  obtain rfl : s = t := Subtype.ext st
  exact Sigma.ext rfl xy

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
