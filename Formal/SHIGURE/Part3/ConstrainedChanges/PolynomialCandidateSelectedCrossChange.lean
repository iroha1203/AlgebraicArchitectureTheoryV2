import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafTest

/-! # Supported sheaf changes between distinct translation indices

## Implementation notes

The native preservation theorem of Construction 7.5 acts on both
chosen diagram generators and cross-index representatives. Work
before imposing invertibility to use the same argument for both.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (V : (v : Q.shape.Vertex) → DeclarationContext (diagramPresentation Q v))
    {X : Scheme.{u}} {a : P.shape.Vertex} {b : Q.shape.Vertex}
    (I : Interpretation (P.theory a) (Q.theory b))
    (h : RepresentativeSupported (crossDiagramInterpretation I) (U a) (V b))
    {B : SheafPolynomialModel X (P.theory a) (P.rank a) (P.degree a).toSheaf}
    {C : SheafPolynomialModel X (Q.theory b) (Q.rank b) (Q.degree b).toSheaf}
    (H : SheafPolynomialChange I B C)

/-- Preservation lemma for Construction 7.5. The sheaf change between two translation indices
supplies the total and quantity equations on each test with named Laws. -/
theorem ambientCrossPreserves (Y : Scheme.{u}) (g : Y ⟶ X) :
    PrimitivePreserves (crossDiagramInterpretation I)
      (ambientSheafTest P B Y g) (ambientSheafTest Q C Y g) (H.onSort.eval Y g) where
  total := (H.preserves Y g).total
  quantity := (H.preserves Y g).quantity
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- Theorem 8.6, step 5. The retained components preserve all selected
replacement terms by closure under the original representative. This works
for rectangular sheaf maps of arbitrary rank. -/
theorem selectedCrossPreserves (Y : Scheme.{u}) (g : Y ⟶ X) :
    PrimitivePreserves (h.restrictedInterpretation)
      (selectedSheafTest P U B Y g) (selectedSheafTest Q V C Y g)
      (fun s : Selected.SortName (U a) => H.onSort.eval Y g s.val) := by
  have native := ambientNativePreserves (I := crossDiagramInterpretation I)
    (U := U a) (V := V b) h
    _ _ _ (ambientCrossPreserves I H Y g)
  let f := eqToHom (selectedSheafTest_eq P U B Y g) ≫ native.toModelHom ≫
    (h.restrictedInterpretation).pullback.map
      (eqToHom (selectedSheafTest_eq Q V C Y g).symm)
  apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
  refine ⟨f, ?_⟩
  intro s x
  simp only [f, Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
    PrimitivePreserves.toModelHom_apply]
  rfl

/-- Theorem 8.6, step 5. The selected equation interpretation takes the
actual sheaf change to one with the same retained module maps. -/
def selectedCrossChange :
    SheafPolynomialChange (crossSelectedEquationInterpretation (U a) (V b) h.restrictedInterpretation)
      (selectedSheafVertex P U B) (selectedSheafVertex Q V C) where
  onSort s := H.onSort s.val
  preserves Y g := {
    total := (selectedCrossPreserves U V I h H Y g).total
    quantity := (selectedCrossPreserves U V I h H Y g).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
