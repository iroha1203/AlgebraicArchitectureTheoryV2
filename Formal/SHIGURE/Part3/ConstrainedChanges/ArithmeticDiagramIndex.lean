import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramObjects
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # Vertex Laws over the original translation groupoid of Definition 8.5 -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)

/-- Compiling vertex Laws leaves the index groupoid, the theory squares and
all four families of marked names unchanged. -/
def index : OriginalDiagramIndex (fun i => (L i).compile) Q same where
  theory := ⟨T.theory.map, T.theory.map_id, T.theory.map_comp, T.theory.square⟩
  rank_map := T.rank_map
  sharedSource := ⟨T.sharedSource.map, T.sharedSource.map_id, T.sharedSource.map_comp,
    T.sharedSource.sort_map⟩
  sharedTarget := ⟨T.sharedTarget.map, T.sharedTarget.map_id, T.sharedTarget.map_comp,
    T.sharedTarget.sort_map⟩
  fixed := ⟨T.fixed.map, T.fixed.map_id, T.fixed.map_comp, T.fixed.sort_map⟩
  parameter := ⟨T.parameter.map, T.parameter.map_id, T.parameter.map_comp, T.parameter.sort_map⟩

end SHIGURE.ConstrainedChanges.DiagramLaws
