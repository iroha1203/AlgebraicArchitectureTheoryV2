import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafTest

/-! # Selecting translated sheaf changes of Theorem 8.6

## Implementation notes

Apply the finite diagram's native preservation theorem at every test,
then return to the original named polynomial equations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (trees : DiagramPathTrees P)
    (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

    {X : Scheme.{u}} {e : P.shape.Edge}
    {B : SheafPolynomialModel X (P.theory e.1) (P.rank e.1) (P.degree e.1).toSheaf}
    {C : SheafPolynomialModel X (P.theory e.2.1) (P.rank e.2.1) (P.degree e.2.1).toSheaf}
    (H : SheafPolynomialChange (P.interpretation e) B C)

/-- API for Construction 7.5. Tagging required equations keeps the
translated primitive conditions of the original sheaf change. -/
theorem ambientSheafPreserves (Y : Scheme.{u}) (g : Y ⟶ X) :
    PrimitivePreserves (diagramRepresentative (P := P) e)
      (ambientSheafTest P B Y g) (ambientSheafTest P C Y g) (H.onSort.eval Y g) where
  total := (H.preserves Y g).total
  quantity := (H.preserves Y g).quantity
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- Theorem 8.6, step 5. The retained components preserve all selected
replacement terms by closure under the original generator. This works
for rectangular sheaf maps of arbitrary rank. -/
theorem selectedSheafPreserves (Y : Scheme.{u}) (g : Y ⟶ X) :
    PrimitivePreserves (diagramSelectedEdge P U trees closed e)
      (selectedSheafTest P U B Y g) (selectedSheafTest P U C Y g)
      (fun s : Selected.SortName (U e.1) => H.onSort.eval Y g s.val) := by
  have native := ambientNativePreserves (I := diagramRepresentative (P := P) e)
    (U := U e.1) (V := U e.2.1) (closed.representative (Quiver.Hom.toPath e.2.2))
    _ _ _ (ambientSheafPreserves P H Y g)
  let f := eqToHom (selectedSheafTest_eq P U B Y g) ≫ native.toModelHom ≫
    (diagramSelectedEdge P U trees closed e).pullback.map
      (eqToHom (selectedSheafTest_eq P U C Y g).symm)
  apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
  refine ⟨f, ?_⟩
  intro s x
  simp only [f, Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
    PrimitivePreserves.toModelHom_apply]
  rfl

/-- Theorem 8.6, step 5. The selected equation generator takes the
actual sheaf change to one with the same retained module maps. -/
def selectedSheafEdge :
    SheafPolynomialChange (diagramSelectedEquationEdge P U trees closed e)
      (selectedSheafVertex P U B) (selectedSheafVertex P U C) where
  onSort s := H.onSort s.val
  preserves Y g := {
    total := (selectedSheafPreserves P U trees closed H Y g).total
    quantity := (selectedSheafPreserves P U trees closed H Y g).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
