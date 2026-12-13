import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedSheafColumns
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedCoefficients

/-! # The representative under a common-shape comparison

## Implementation notes

Use the supplied quotient-class equation of Construction 7.5.
All casts here concern vertex names and their theory objects.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)

open RealizationFamilies PolynomialCandidateNativePins
variable {i j : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (φ : i ⟶ j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D0" => independentDiagramAtShape (same i) D.val D.property
local notation "E0" => independentDiagramAtShape (same j) E.val E.property
local notation "vD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property v
local notation "vE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property v
local notation "pD" => nativeVertex_atShape (P i) D.val D.property S (same i) v
local notation "pE" => nativeVertex_atShape (P j) E.val E.property S (same j) v

/-- Theorem 8.6. The vertex of an independent comparison of Definition
8.5 has the actual prescribed representative as base when both vertices
are read at their original sorts. -/
theorem nativeIndexedBase (f : (D0).obj w ⟶ (E0).obj w)
    (base : f.base ≫ eqToHom vE = eqToHom vD ≫ J.theory.map φ v) :
    (presentNativeArrow pD pE f).base = ObjectProperty.homMk (Theory.ofInterpretation
      (indexedOriginalRepresentative P S same J U A φ v)) := by
  have eq := (presentNativeArrow_base pD pE vD vE
    (originalPolynomialTheoryAtShape_eq (P i) S (same i) v)
    (originalPolynomialTheoryAtShape_eq (P j) S (same j) v) f (J.theory.map φ v)).mpr base
  rw [← A.index_base φ v, interpretationAtShape_class] at eq
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using eq

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
