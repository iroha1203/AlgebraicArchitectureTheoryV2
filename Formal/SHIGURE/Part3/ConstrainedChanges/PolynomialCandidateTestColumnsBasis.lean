import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumnsAtShape
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameRecovery

/-! # Detecting a basis after reading the retained columns

## Implementation notes

A selected column has precisely its original module map.
Reindexing changes its sort tag, and the comparison with the
re-extracted object is invertible on every state.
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

variable {Y : Scheme.{u}} (q : Y ⟶ T.left) {n : ℕ}
local notation "L" => Marked.freeModuleSheaf Y n

/-- Theorem 8.6. A selected local column read as a frame of
Definition 8.5 is itself a frame on the original test. -/
theorem columnsAtShape_test_frame (p : Points L ((nativePolynomialPullback q).obj vertex))
    (h : IsIso (testColumns q inc L p).2) : IsIso p.2 := by
  cases same
  have he : columnsAtShape P U trees closed fs ft fq es us D law P.shape rfl v =
      selectedNativeColumn U D v := by
    funext M
    simp only [columnsAtShape, presentNativeColumns, eqToHom_refl,
      PolynomialCandidateNativePins.map_id, Function.id_comp, Function.comp_id]
    rfl
  rw [he] at h
  rcases p with ⟨s,x⟩
  rw [selectedNativeColumn_test] at h
  exact h

/-- Theorem 8.6. The evaluation comparison of Definition 8.5
reflects invertibility of the local columns by its inverse. -/
theorem frame_of_map_isIso {A B : TotalCategory (sheafPolynomialDiagramSemantics Y)}
    (u : A ≅ B) (p : Points L A)
    (h : IsIso (PolynomialCandidateNativePins.map L u.hom p).2) : IsIso p.2 := by
  have back := map_frame_isIso u.symm _ h
  have e := congrFun (PolynomialCandidateNativePins.map_comp L u.hom u.inv) p
  rw [u.hom_inv_id, PolynomialCandidateNativePins.map_id] at e
  exact Eq.mp (congrArg (fun x : Points L A => IsIso x.2) e.symm) back

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
