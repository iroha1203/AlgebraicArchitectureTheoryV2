import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedWholeShape

/-! # The original index supplies the quotient theory iso at every compared vertex -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialIndexedOriginalDiagrams

/-- Transport an original vertex along an equality of presentations. -/
abbrev vertexOfEq {A B : FiniteDiagramPresentation.{u}} (h : A = B) :=
  (PolynomialCandidateCommonShape.quiverOfEq h).obj

/-- Matched source and target vertices give the same vertex of the common shape. -/
theorem targetVertexAtCommon {A B S : FiniteDiagramPresentation.{u}}
    (a : A = S) (b : B = S) (z : A.Vertex) :
    vertexOfEq b (vertexOfEq (a.trans b.symm) z) = vertexOfEq a z := by
  cases a
  cases b
  rfl

variable {k : Type u} [CommRing k]

/-- Reading the theory at the transported vertex returns the original vertex theory. -/
theorem originalTheory_atShape (P : PolynomialDiagramSpec k) {S : FiniteDiagramPresentation.{u}}
    (h : P.shape = S) (z : P.shape.Vertex) :
    theoryAtShape P S h (vertexOfEq h z) = polynomialCandidateVertexTheory P z := by
  cases h
  rfl

variable {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalTheoryIndex P S same)
    {i j : I} (φ : i ⟶ j) (z : (P i).shape.Vertex)

/-- Read the matched target vertex through the two given common-shape identifications. -/
abbrev comparedVertex := vertexOfEq ((same i).trans (same j).symm) z

omit [Groupoid I] in
/-- The target theory at the common vertex equals the theory at its matched original vertex. -/
theorem targetTheory_atShape :
    theoryAtShape (P j) S (same j) (vertexOfEq (same i) z) =
      polynomialCandidateVertexTheory (P j) (comparedVertex (same := same) (j := j) z) :=
  (congrArg (theoryAtShape (P j) S (same j))
    (targetVertexAtCommon (same i) (same j) z)).symm.trans
    (originalTheory_atShape (P j) (same j) (comparedVertex (same := same) (j := j) z))

/-- The original index arrow gives the whole theory iso of the same
compared vertex, including its inverse. The two original vertex theories
are reindexed by the given equalities of diagram shapes. -/
def originalIndexVertexTheoryIso :
    (P i).theory z ≅ (P j).theory (comparedVertex (same := same) (j := j) z) :=
  (ObjectProperty.ι _).mapIso (
    eqToIso (originalTheory_atShape (P i) (same i) z).symm ≪≫
      ((OriginalTheoryIndex.toTheoryIndex P S same J).theory (vertexOfEq (same i) z)).mapIso (asIso φ) ≪≫
      eqToIso (targetTheory_atShape (same := same) (j := j) z))

/-- The theory arrow has its actual interpretation representative,
with the same sort action as that quotient arrow. -/
def originalIndexVertexInterpretation :
    Interpretation ((P i).theory z) ((P j).theory (comparedVertex (same := same) (j := j) z)) :=
  polynomialTheoryRepresentative (originalIndexVertexTheoryIso J φ z).hom

/-- The chosen interpretation represents the actual original index theory arrow. -/
theorem originalIndexVertexInterpretation_arrow :
    Theory.ofInterpretation (originalIndexVertexInterpretation J φ z) =
      (originalIndexVertexTheoryIso J φ z).hom :=
  polynomialTheoryRepresentative_arrow _

/-- Sort index for Definition 8.5. Reading the underlying signature supplies the labels transported
by a theory isomorphism at a vertex. -/
abbrev SortType (A : PolynomialTheory.{u}) := A.obj.signature.SortType

/-- Compute the Definition 8.5 sort action of a theory isomorphism after identifying both endpoint
theories. -/
private theorem transported_sort {A B U V : PolynomialTheory.{u}}
    (left : A = B) (right : U = V) (e : B ≅ U) (s : SortType A) :
    Theory.sortMap ((ObjectProperty.ι _).mapIso (eqToIso left ≪≫ e ≪≫ eqToIso right)).hom s =
      cast (congrArg SortType right) (Theory.sortMap e.hom.hom (cast (congrArg SortType left) s)) := by
  cases left
  cases right
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, cast_eq, Functor.mapIso_hom]
  rfl

/-- The selected representative uses the original index's sort action,
with just the two dependent shape identifications. -/
theorem originalIndexVertexInterpretation_onSort (s : ((P i).signature z).SortType) :
    (originalIndexVertexInterpretation J φ z).onSort s =
      cast (congrArg SortType (targetTheory_atShape (same := same) (j := j) z))
        (Theory.sortMap (J.map φ (vertexOfEq (same i) z)).hom
          (cast (congrArg SortType (originalTheory_atShape (P i) (same i) z).symm) s)) := by
  rw [← Theory.sortMap_ofInterpretation, originalIndexVertexInterpretation_arrow]
  exact transported_sort (originalTheory_atShape (P i) (same i) z).symm
    (targetTheory_atShape (same := same) (j := j) z)
    (((OriginalTheoryIndex.toTheoryIndex P S same J).theory (vertexOfEq (same i) z)).mapIso (asIso φ)) s

/-- Use the matched vertex equality to express the target rank in the common shape for Definition
8.5. -/
private theorem rankAtOriginalVertex (B : PolynomialDiagramSpec k) {W : FiniteDiagramPresentation.{u}}
    (h : B.shape = W) (z : B.shape.Vertex) {v : W.Vertex} (hv : vertexOfEq h z = v)
    (s : SortType (theoryAtShape B W h v)) :
    B.rank z (cast (congrArg SortType
      ((congrArg (theoryAtShape B W h) hv).symm.trans (originalTheory_atShape B h z))) s) =
      rankAtShape B W h v s := by
  subst v
  cases h
  rfl

/-- Return the common source rank to its original sort via the shape equality in the Definition 8.5
rank check. -/
private theorem originalRankAtShape (B : PolynomialDiagramSpec k) {W : FiniteDiagramPresentation.{u}}
    (h : B.shape = W) (z : B.shape.Vertex) (s : (B.signature z).SortType) :
    rankAtShape B W h (vertexOfEq h z)
      (cast (congrArg SortType (originalTheory_atShape B h z).symm) s) = B.rank z s := by
  cases h
  rfl

/-- The actual original index supplies the chart rank normalization
through the original interpretation, without deriving rank equality
from the existence of a module isomorphism. -/
theorem originalIndexVertexRank (D : OriginalDiagramIndex P S same)
    (s : ((P i).signature z).SortType) :
    (P j).rank (comparedVertex (same := same) (j := j) z)
      ((originalIndexVertexInterpretation D.theory φ z).onSort s) = (P i).rank z s := by
  rw [originalIndexVertexInterpretation_onSort]
  exact (rankAtOriginalVertex (P j) (same j) (comparedVertex (same := same) (j := j) z)
    (targetVertexAtCommon (same i) (same j) z) _).trans
    ((D.rank_map φ (vertexOfEq (same i) z) _).trans (originalRankAtShape (P i) (same i) z s))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
