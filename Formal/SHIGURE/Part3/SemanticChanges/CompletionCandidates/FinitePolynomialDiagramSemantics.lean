import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramData
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalCoherence

/-! # Independent all-algebra polynomial diagrams

Each vertex is an independently supplied lawful natural model. Each generator
is an independently supplied natural linear change satisfying the original
typed primitive equations on every algebra. Named path equations, actual
closed reducts and the displayed extra conditions are object conditions.
Neither a coefficient candidate nor a witness of candidate generation is an
input. Coordinates are extracted afterwards by the completed correspondences.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory PolynomialRealizations

namespace PolynomialDiagramSpec

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- The original fixed interpretation along every finite path. -/
abbrev pathInterpretation {a b : P.shape.Vertex} (p : Quiver.Path a b) :=
  diagramPathInterpretation P.shape P.theory P.interpretation p

/-- The empty path retains the original identity interpretation. -/
theorem pathInterpretation_nil (a : P.shape.Vertex) :
    P.pathInterpretation (Quiver.Path.nil : Quiver.Path a a) =
      Interpretation.identity (P.theory a) := by
  simp only [pathInterpretation, diagramPathInterpretation]

/-- Appending a generator composes the two original theory interpretations. -/
theorem pathInterpretation_cons {a b c : P.shape.Vertex}
    (p : Quiver.Path a b) (e : b ⟶ c) :
    P.pathInterpretation (p.cons e) =
      (P.interpretation ⟨b, c, e⟩).comp (P.pathInterpretation p) := by
  simp only [pathInterpretation, diagramPathInterpretation]

/-- A named path equation retains its original equality of target sort names. -/
theorem namedSortEquality {a b : P.shape.Vertex} {p q : Quiver.Path a b}
    (related : P.shape.NamedRelation p q) :
    (P.pathInterpretation p).onSort = (P.pathInterpretation q).onSort := by
  cases related with
  | named r => exact (P.relationTyping r).onSort_eq

/-- A genuinely closed inclusion derives fixed-vocabulary relation emptiness. -/
def fixedRelationEmpty (f : P.FixedBlock) : IsEmpty (P.fixedSignature f).Rel :=
  ⟨fun r => isEmptyElim ((P.fixedNames f).val.onRel r)⟩

/-- The same original inclusion excludes fixed partial symbols in polynomial mode. -/
def fixedPartialEmpty (f : P.FixedBlock) : IsEmpty (P.fixedSignature f).Partial :=
  ⟨fun p => isEmptyElim ((P.fixedNames f).val.onPartial p)⟩

attribute [instance] fixedRelationEmpty fixedPartialEmpty

end PolynomialDiagramSpec

variable {k R : Type u} [CommRing k] [CommRing R]

/-- Compose independently supplied all-algebra families along the genuine
path. In particular, long paths do not become additional finite input data. -/
def diagramPathFamily (P : PolynomialDiagramSpec k)
    (H : (e : P.shape.Edge) → NaturalLinearStateFamily R (P.interpretation e).onSort
      (P.rank e.1) (P.rank e.2.1))
    {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    NaturalLinearStateFamily R (P.pathInterpretation p).onSort (P.rank a) (P.rank b) :=
  @Quiver.Path.rec P.shape.Vertex P.shape.quiver a
    (fun b p => NaturalLinearStateFamily R (P.pathInterpretation p).onSort (P.rank a) (P.rank b))
    (cast (congrArg (fun i : Interpretation (P.theory a) (P.theory a) =>
      NaturalLinearStateFamily R i.onSort (P.rank a) (P.rank a))
        (P.pathInterpretation_nil a).symm) (identityLinearStateFamily R (P.rank a)))
    (fun {b c} p e ih =>
      cast (congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
        NaturalLinearStateFamily R i.onSort (P.rank a) (P.rank c))
          (P.pathInterpretation_cons p e).symm) ((H ⟨b, c, e⟩).comp ih)) b p

/-- The original models, boundedness and natural state maps before imposing
diagram relations, fixed reducts or the extra equation-and-unit locus. -/
structure NaturalDiagramData (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] where
  models : (v : P.shape.Vertex) → NaturalModel R (P.theory v) (P.rank v)
  bounds : ∀ v, (models v).val.HasDegreeBounds (P.degree v)
  edge : (e : P.shape.Edge) →
    NaturalLinearPrimitiveChange (P.interpretation e) (models e.1) (models e.2.1)
  shared : ∀ e, fixesSharedSorts (P.sharedSorts e) (P.sharedRanks e) (edge e).val
  parameters : (p : P.Parameter) → Fin (P.rank (P.parameterVertex p) (P.parameterSort p)) → R

namespace NaturalDiagramData

variable {P : PolynomialDiagramSpec k} (D : NaturalDiagramData P R)

/-- Evaluate the original state families along the path, without matrix extraction. -/
abbrev pathFamily {a b : P.shape.Vertex} (p : Quiver.Path a b) :=
  diagramPathFamily P (fun e => (D.edge e).val) p

/-- Every path also gives the actual change of the original lawful models. -/
def pathChange (D : NaturalDiagramData P R) {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    NaturalLinearPrimitiveChange (P.pathInterpretation p) (D.models a) (D.models b) :=
  @Quiver.Path.rec P.shape.Vertex P.shape.quiver a
    (fun b p => NaturalLinearPrimitiveChange (P.pathInterpretation p) (D.models a) (D.models b))
    (cast (congrArg (fun i : Interpretation (P.theory a) (P.theory a) =>
        NaturalLinearPrimitiveChange i (D.models a) (D.models a))
          (P.pathInterpretation_nil a).symm)
        ⟨identityLinearStateFamily R (P.rank a), by
          intro S inst alg
          change PrimitivePreserves (Interpretation.identity (P.theory a))
            ((D.models a).evaluate S) ((D.models a).evaluate S) (fun _ x => x)
          exact (primitiveIdentity ((D.models a).evaluate S)).property⟩)
    (fun {b c} p e ih =>
      cast (congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
        NaturalLinearPrimitiveChange i (D.models a) (D.models c))
          (P.pathInterpretation_cons p e).symm)
        ((D.edge ⟨b, c, e⟩).comp ih)) b p

/-- Projection to the original natural family commutes with the same
explicit transport of the fixed interpretation. -/
private theorem pathChange_cast_family {a b : P.shape.Vertex}
    {i j : Interpretation (P.theory a) (P.theory b)} (same : i = j)
    (H : NaturalLinearPrimitiveChange i (D.models a) (D.models b)) :
    (cast (congrArg (fun v => NaturalLinearPrimitiveChange v (D.models a) (D.models b))
      same) H).val =
        cast (congrArg (fun v : Interpretation (P.theory a) (P.theory b) =>
          NaturalLinearStateFamily R v.onSort (P.rank a) (P.rank b)) same) H.val := by
  cases same
  rfl

/-- Recovering the model change retains the whole original composite family. -/
theorem pathChange_family {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (D.pathChange p).val = D.pathFamily p := by
  induction p with
  | nil =>
    simp only [pathChange, pathFamily, diagramPathFamily]
    rw [pathChange_cast_family (D := D) (P.pathInterpretation_nil _).symm]
  | @cons b c p e ih =>
    simp only [pathChange, pathFamily, diagramPathFamily]
    rw [pathChange_cast_family (D := D) (P.pathInterpretation_cons p e).symm]
    simp only [NaturalLinearPrimitiveChange.comp]
    exact congrArg
      (fun H : NaturalLinearStateFamily R (P.pathInterpretation p).onSort (P.rank a) (P.rank b) =>
        cast (congrArg (fun i : Interpretation (P.theory a) (P.theory c) =>
          NaturalLinearStateFamily R i.onSort (P.rank a) (P.rank c))
            (P.pathInterpretation_cons p e).symm) ((D.edge ⟨b, c, e⟩).val.comp H)) ih

/-- All coefficient entries are read from the original independently supplied
models; all matrix entries are read from the original natural state families. -/
def readout : P.RawData R where
  coefficients v := (boundedPrimitivePolynomialEquiv (P.degree v)).symm
    ⟨(D.models v).val, D.bounds v⟩
  matrices e := (D.edge e).val.matrices
  parameters := D.parameters

/-- Extracted coordinates retain their vertex, generator and parameter indices. -/
def coordinates : P.Coordinate → R := P.rawCoordinateEquiv R D.readout

/-- Extracting and evaluating recovers every original primitive family. -/
theorem readout_recovers_vertex (v : P.shape.Vertex) :
    (boundedPrimitivePolynomialEquiv (P.degree v) (D.readout.coefficients v)).val =
      (D.models v).val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply
    ⟨(D.models v).val, D.bounds v⟩)

/-- Generator recovery retains its entire independently supplied natural map. -/
theorem readout_recovers_edge (e : P.shape.Edge) :
    (D.readout.matrices e).toNatural = (D.edge e).val :=
  (D.edge e).val.toNatural_matrices

/-- The path change acts on every original state by its supplied composite maps. -/
theorem pathChange_toModelHom_apply {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (S : Type u) [CommRing S] [Algebra R S] (s : (P.signature a).SortType)
    (x : Fin (P.rank a s) → S) :
    ((D.pathChange p).toModelHom S).hom.onSort s x = (D.pathFamily p).app S s x := by
  change (D.pathChange p).val.app S s x = _
  rw [D.pathChange_family]

end NaturalDiagramData

variable [Algebra k R]

/-- Definition 8.5's independent semantic objects, at the fixed translation
index. The path conditions are stated on every R-algebra and every state;
the extra scalar conditions use generic extraction, as specified in the text. -/
structure SemanticDiagram (P : PolynomialDiagramSpec k) (R : Type u)
    [CommRing R] [Algebra k R] extends NaturalDiagramData P R where
  relations : ∀ (r : P.shape.RelationName)
    (S : Type u) [CommRing S] [Algebra R S]
    (s : (P.signature (P.shape.source r)).SortType)
    (x : Fin (P.rank (P.shape.source r) s) → S)
    (j : Fin (P.rank (P.shape.target r) ((P.pathInterpretation (P.shape.left r)).onSort s))),
    (toNaturalDiagramData.pathFamily (P.shape.left r)).app S s x j =
      (toNaturalDiagramData.pathFamily (P.shape.right r)).app S s x
        (Fin.cast (congrArg (P.rank (P.shape.target r))
          (congrFun (P.relationTyping r).onSort_eq s)) j)
  fixed : ∀ (f : P.FixedBlock) (S : Type u) [CommRing S] [Algebra R S],
    (P.fixedNames f).val.restrict ((models (P.fixedVertex f)).evaluate S).obj =
      ((P.fixedData f).baseChange (algebraMap k R)).toStructure S
  equations : ∀ i, MvPolynomial.aeval toNaturalDiagramData.coordinates (P.extraEquation i) = 0
  units : ∀ i, IsUnit (MvPolynomial.aeval toNaturalDiagramData.coordinates (P.unitValue i))

namespace SemanticDiagram

variable {P : PolynomialDiagramSpec k} (D : SemanticDiagram P R)

/-- The same equation is available on any original named relation proof,
including the two relations of every marked fixed identification. -/
theorem namedPathEquation {a b : P.shape.Vertex} {p q : Quiver.Path a b}
    (related : P.shape.NamedRelation p q)
    (S : Type u) [CommRing S] [Algebra R S] (s : (P.signature a).SortType)
    (x : Fin (P.rank a s) → S)
    (j : Fin (P.rank b ((P.pathInterpretation p).onSort s))) :
    (D.toNaturalDiagramData.pathFamily p).app S s x j =
      (D.toNaturalDiagramData.pathFamily q).app S s x
      (Fin.cast (congrArg (P.rank b) (congrFun (P.namedSortEquality related) s)) j) := by
  cases related with
  | named r => exact D.relations r S s x j

/-- Closed fixed data also satisfies the original full coefficient criterion;
it is derived from actual reduct equality, rather than assumed as a substitute. -/
theorem fixedPolynomialReduct (f : P.FixedBlock) :
    FixedPolynomialReduct (P.fixedNames f).val (P.fixedRanks f)
      (D.models (P.fixedVertex f)).val ((P.fixedData f).baseChange (algebraMap k R)) :=
  (fixedPolynomialReduct_iff_actual_reduct (P.fixedNames f).val (P.fixedRanks f)
    (D.models (P.fixedVertex f)).val ((P.fixedData f).baseChange (algebraMap k R))).2
      (D.fixed f)

/-- A marked forward/inverse pair satisfies its original full path equation
on every algebra, including rectangular ranks over a zero ring. -/
theorem marked_hom_inv (i : P.InverseName)
    (S : Type u) [CommRing S] [Algebra R S]
    (s : (P.signature (P.inverseMark i).source).SortType)
    (x : Fin (P.rank (P.inverseMark i).source s) → S)
    (j : Fin (P.rank (P.inverseMark i).source
      ((P.pathInterpretation ((Quiver.Hom.toPath (P.inverseMark i).hom).cons
        (P.inverseMark i).inv)).onSort s))) :
    (D.toNaturalDiagramData.pathFamily ((Quiver.Hom.toPath (P.inverseMark i).hom).cons
      (P.inverseMark i).inv)).app S s x j =
        (D.toNaturalDiagramData.pathFamily Quiver.Path.nil).app S s x
          (Fin.cast (congrArg (P.rank (P.inverseMark i).source)
            (congrFun (P.namedSortEquality (P.inverseMark i).hom_inv) s)) j) :=
  D.namedPathEquation (P.inverseMark i).hom_inv S s x j

/-- The other original inverse equation is retained, not inferred from a
determinant or a nonzero-ring assumption. -/
theorem marked_inv_hom (i : P.InverseName)
    (S : Type u) [CommRing S] [Algebra R S]
    (s : (P.signature (P.inverseMark i).target).SortType)
    (x : Fin (P.rank (P.inverseMark i).target s) → S)
    (j : Fin (P.rank (P.inverseMark i).target
      ((P.pathInterpretation ((Quiver.Hom.toPath (P.inverseMark i).inv).cons
        (P.inverseMark i).hom)).onSort s))) :
    (D.toNaturalDiagramData.pathFamily ((Quiver.Hom.toPath (P.inverseMark i).inv).cons
      (P.inverseMark i).hom)).app S s x j =
        (D.toNaturalDiagramData.pathFamily Quiver.Path.nil).app S s x
          (Fin.cast (congrArg (P.rank (P.inverseMark i).target)
            (congrFun (P.namedSortEquality (P.inverseMark i).inv_hom) s)) j) :=
  D.namedPathEquation (P.inverseMark i).inv_hom S s x j

end SemanticDiagram

end SHIGURE.SemanticChanges.CompletionCandidates
