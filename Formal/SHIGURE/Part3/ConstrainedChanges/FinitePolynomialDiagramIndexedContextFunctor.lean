import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedCoefficients

/-! # Supported contexts and indexed native comparisons

For Theorem 8.6, the support conditions let us restrict each native comparison
directly. Extensionality and the action on points give the functor laws.
We also identify comparison words with native arrows. The compatibility of
this identification with restriction is proved in FinitePolynomialDiagramProperTerminals.
-/

universe u
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Every original cross-index comparison is a word between the literal
arithmetic quotes of those same independent original diagrams. The endpoint
identifications use the established whole-object recovery equalities. -/
def indexedDiagramQuotedHomEquiv (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    (indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶
      indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E)) ≃ (D ⟶ E) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (indexedDiagramNativeHomEquiv (R := R) P Q same T _ _).trans
    (Iso.homCongr (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))
      (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T E)))

/-- Evaluating the word obtained from any original native comparison
recovers that same whole comparison, including its index and inverse states. -/
theorem indexedDiagramQuotedHomEquiv_apply_symm
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    ∀ a : D ⟶ E, indexedDiagramQuotedHomEquiv (R := R) P Q same T D E
      ((indexedDiagramQuotedHomEquiv (R := R) P Q same T D E).symm a) = a := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E).apply_symm_apply

/-- Every comparison word is recovered as that same syntax-groupoid arrow;
the converse is not restricted to a selected set of generated comparisons. -/
theorem indexedDiagramQuotedHomEquiv_symm_apply
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    ∀ w : indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶
      indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E),
      (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E).symm
        (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E w) = w := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  exact (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E).symm_apply_apply

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Whole-object quote recovery conjugates the same arithmetic evaluation;
it therefore preserves composition of arbitrary comparison words. -/
theorem indexedDiagramQuotedHomEquiv_comp
    (D E F : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    ∀ (w : indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶
        indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E))
      (z : indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E) ⟶
        indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P F)),
      indexedDiagramQuotedHomEquiv (R := R) P Q same T D F (w ≫ z) =
        indexedDiagramQuotedHomEquiv (R := R) P Q same T D E w ≫
          indexedDiagramQuotedHomEquiv (R := R) P Q same T E F z := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  intro w z
  change Iso.homCongr (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))
      (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T F))
      ((indexedDiagramEvaluation (R := R) P Q same T).map (w ≫ z)) = _
  rw [CategoryTheory.Functor.map_comp]
  exact Iso.homCongr_comp _ _ _ _ _

/-- The literal quoted object's identity word returns the original identity
comparison at its specified index. -/
theorem indexedDiagramQuotedHomEquiv_id (D : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    indexedDiagramQuotedHomEquiv (R := R) P Q same T D D (𝟙 _) = 𝟙 D := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  change Iso.homCongr (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))
      (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D))
      ((indexedDiagramEvaluation (R := R) P Q same T).map (𝟙 _)) = _
  rw [CategoryTheory.Functor.map_id]
  change (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D)).inv ≫
    𝟙 _ ≫ (eqToIso (indexedDiagramSyntaxObject_toCandidate (R := R) P Q same T D)).hom = 𝟙 D
  rw [Category.id_comp, Iso.inv_hom_id]

/-- Inverting the same comparison word returns the inverse of its original
whole native comparison, including the inverse index and every inverse state. -/
theorem indexedDiagramQuotedHomEquiv_inv
    (D E : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) P Q same T
    ∀ w : indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P D) ⟶
      indexedDiagramSyntaxObject P R (indexedSemanticCandidate (R := R) P E),
      indexedDiagramQuotedHomEquiv (R := R) P Q same T E D (Groupoid.inv w) =
        Groupoid.inv (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E w) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedCandidateGroupoid (R := R) P Q same T
  intro w
  apply (cancel_mono (indexedDiagramQuotedHomEquiv (R := R) P Q same T D E w)).1
  rw [← indexedDiagramQuotedHomEquiv_comp (R := R) P Q same T E D E,
    Groupoid.inv_comp, indexedDiagramQuotedHomEquiv_id, Groupoid.inv_comp]

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R]

/-- Projecting a whole model equality-conjugated Iso keeps precisely those
two original polynomial theory equality transports. -/
theorem polynomialTotalIsoCongr_base
    {X Y X' Y' : TotalCategory (polynomialTotalSemantics R)}
    (source : X' = X) (target : Y' = Y) (e : X ≅ Y) :
    (Iso.isoCongr (eqToIso source).symm (eqToIso target).symm e).hom.base =
      eqToHom (congrArg (fun Z : TotalCategory (polynomialTotalSemantics R) => Z.base) source) ≫
        e.hom.base ≫
          eqToHom (congrArg (fun Z : TotalCategory (polynomialTotalSemantics R) => Z.base) target).symm := by
  let forget := Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)
  change forget.map (eqToHom source ≫ e.hom ≫ eqToHom target.symm) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

/-- The actual selected endpoint base is the same derived context theory
Iso. State construction does not alter the original index or quotient base. -/
theorem indexedContextSelectedEndpoint_base (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    (indexedContextSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A a v).toIso.hom.base =
      (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A a.index v).hom := rfl

/-- The actual whole context vertex Iso has the same original specified
index arrow in the derived supported theory functor. -/
theorem indexedContextVertexIso_base (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex) :
    (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A a v).hom.base =
      (indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A).map a.index v := by
  dsimp only [indexedContextVertexIso]
  rw [polynomialTotalIsoCongr_base, indexedContextSelectedEndpoint_base]
  change eqToHom (supportedTheoryAtShape (P D.1) (U D.1) (trees D.1) (closed D.1)
      (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1)
      (extraSupport D.1) (unitSupport D.1) Q (same D.1) v) ≫
    (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A a.index v).hom ≫
      eqToHom (supportedTheoryAtShape (P E.1) (U E.1) (trees E.1) (closed E.1)
        (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1)
        (extraSupport E.1) (unitSupport E.1) Q (same E.1) v).symm = _
  dsimp only [indexedContextTheoryIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, CategoryTheory.Functor.mapIso_hom, asIso_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

/-- Every actual context vertex Iso commutes with forgetting retained
names on every coefficient algebra, using the same original native Iso. -/
theorem indexedContextVertexIso_points (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra R K]
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape (Cctx D.1) Q (same D.1)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D).2 v)) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport E K v
      (PolynomialIndexedPoints.map K
        (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport A a v).hom p) =
      PolynomialIndexedPoints.map K (a.vertexIso v).hom
        (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D K v p) := by
  let source := eqToIso (contextTotalAtShape_eq (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 v)
  let target := eqToIso (contextTotalAtShape_eq (P E.1) (U E.1) (trees E.1) (closed E.1) (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1) (unitSupport E.1) Q (same E.1) E.2 v)
  have first := congrArg
    (fun t : PolynomialIndexedPoints.Points K
        (contextSelectedTotalModel E.2 (U E.1 (vertexOriginal E.1 v))) =>
      PolynomialIndexedPoints.map K
        (eqToHom (originalTotalAtShape_eq (P E.1) Q (same E.1) E.2 v).symm)
        (contextPointsForget E.2 (U E.1 (vertexOriginal E.1 v)) K t))
    (PolynomialIndexedPoints.isoCongr_points K source target
      (indexedContextSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a v).toIso p)
  have second := congrArg
    (PolynomialIndexedPoints.map K
      (eqToHom (originalTotalAtShape_eq (P E.1) Q (same E.1) E.2 v).symm))
    (indexedContextSelectedEndpoint_points P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a v K
      (PolynomialIndexedPoints.map K source.hom p))
  have third := PolynomialIndexedPoints.isoCongr_points K
    (eqToIso (originalTotalAtShape_eq (P D.1) Q (same D.1) D.2 v)).symm
    (eqToIso (originalTotalAtShape_eq (P E.1) Q (same E.1) E.2 v)).symm
    (a.vertexIso v)
    (contextPointsForget D.2 (U D.1 (vertexOriginal D.1 v)) K
      (PolynomialIndexedPoints.map K source.hom p))
  exact first.trans (second.trans third)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

variable (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- The actual finite context object in the same common-shape presentation
forgets only retained-name witnesses; both whole object equality transports
are the original ones. -/
def diagramContextPointsForgetAtShape
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : S.Vertex) :
    PolynomialIndexedPoints.Points K
        (totalAtShape Cspec S same
          (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport D) v) →
      PolynomialIndexedPoints.Points K (totalAtShape P S same D v) :=
  PolynomialIndexedPoints.map K (eqToHom (originalTotalAtShape_eq P S same D v).symm) ∘
  contextPointsForget D (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)) K ∘
  PolynomialIndexedPoints.map K (eqToHom
    (contextTotalAtShape_eq P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport S same D v))

/-- The actual context generator is the same original all-algebra state
map on retained names. This concerns the original whole generator, with its
original α, not a representative picked from its semantic image. -/
theorem diagramContextEdgePointsAtShape
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (e : S.Edge)
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape Cspec S same
        (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D) e.1)) :
    diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport S same D K e.2.1
      (PolynomialIndexedPoints.map K
        (edgeAtShape Cspec S same
          (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport D) e) p) =
      PolynomialIndexedPoints.map K (edgeAtShape P S same D e)
        (diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same D K e.1 p) := by
  cases same
  dsimp only [diagramContextPointsForgetAtShape, Function.comp_apply]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  rcases p with ⟨s,x⟩
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

omit [Groupoid I] in
/-- The actual family context edge reads the same original edge on every
algebra. The comparison index is not needed to compute an original edge. -/
theorem indexedContextEdge_points (D : IndexedSemanticDiagram P (R := R))
    (K : Type u) [CommRing K] [Algebra R K] (e : Q.Edge)
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape (Cctx D.1) Q (same D.1)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 e.1)) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K e.2.1
      (PolynomialIndexedPoints.map K
        (edgeAtShape (Cctx D.1) Q (same D.1)
          (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 e) p) =
      PolynomialIndexedPoints.map K (edgeAtShape (P D.1) Q (same D.1) D.2 e)
        (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K e.1 p) :=
  diagramContextEdgePointsAtShape (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1)
    (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K e p

/-- Every original edge square restricts with the same shared vertex Isos.
The full native square follows from the original base square and all-K
point readouts, so original total-category compositors are retained. -/
theorem indexedContextVertexIso_square (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) (e : Q.Edge) :
    (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a e.1).hom ≫
        edgeAtShape (Cctx E.1) Q (same E.1)
          (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E).2 e =
      edgeAtShape (Cctx D.1) Q (same D.1)
          (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 e ≫
        (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a e.2.1).hom := by
  apply PolynomialIndexedPoints.hom_ext
  · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      indexedContextVertexIso_base, edgeAtShape_base]
    exact (indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A).square a.index e
  · intro K inst alg
    funext p
    apply indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K e.2.1
    simp only [PolynomialIndexedPoints.map_comp, Function.comp_apply]
    rw [indexedContextEdge_points, indexedContextVertexIso_points,
      indexedContextVertexIso_points, indexedContextEdge_points]
    have original := congrArg (fun h => PolynomialIndexedPoints.map K h) (a.square e)
    simpa only [PolynomialIndexedPoints.map_comp, Function.comp_apply] using
      congrFun original
        (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K e.1 p)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory

variable {I : Type u} [Groupoid.{u} I]

/-- Original name and prescribed-rank correspondences extend to all full
vector labels by that same rank cast. This does not introduce a native
state action or assume a completed context comparison. -/
def RankedLabels.mapVectors (A B : RankedLabels (I := I))
    (names : A.labels ⟶ B.labels)
    (ranks : ∀ i p, B.rank i (names.app i p) = A.rank i p)
    (K : Type u) : A.vectors K ⟶ B.vectors K where
  app i p := ⟨names.app i p.1,
    cast (congrArg (fun n => Fin n → K) (ranks i p.1).symm) p.2⟩
  naturality {i j} φ := by
    funext ⟨p,x⟩
    refine Sigma.ext (congrFun (names.naturality φ) p) ?_
    exact ((cast_heq _ _).trans (cast_heq _ x)).trans
      (((cast_heq _ _).trans (cast_heq _ x)).symm)

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

local notation "CTctx" => indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Forget the retained sharedSource name using its actual original correspondence.
No map of full state vectors is part of the input data. -/
def indexedContextSharedSourceNamesForget (A : IndexedContextInput P Q same T U) (v : Q.Vertex) :
    ((TCctx A).sharedSource.toFunctor v) ⟶ (T.sharedSource.toFunctor v) where
  app i p := ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val
  naturality {i j} φ := by
    funext p
    exact indexedContextSharedSourceNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p

/-- The retained sharedSource full-vector labels use only their same original
names and prescribed rank transports. -/
def indexedContextSharedSourceLabelsForget (A : IndexedContextInput P Q same T U)
    (K : Type u) (v : Q.Vertex) :
    (((TCctx A).sharedSource.toRankedLabels (TCctx A).rank_map v).vectors K) ⟶
      ((T.sharedSource.toRankedLabels T.rank_map v).vectors K) :=
  RankedLabels.mapVectors _ _
    (indexedContextSharedSourceNamesForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v)
    (fun i p => by
      change rankAtShape (P i) Q (same i) v
          (sharedSourceSort (P i) Q (same i) v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) =
        rankAtShape (Cctx i) Q (same i) v (sharedSourceSort (Cctx i) Q (same i) v p)
      exact (congrArg (rankAtShape (P i) Q (same i) v)
        (contextSharedSourceSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)).symm.trans
          (congrFun (contextRankAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) _).symm) K

/-- Forget the retained sharedTarget name using its actual original correspondence.
No map of full state vectors is part of the input data. -/
def indexedContextSharedTargetNamesForget (A : IndexedContextInput P Q same T U) (v : Q.Vertex) :
    ((TCctx A).sharedTarget.toFunctor v) ⟶ (T.sharedTarget.toFunctor v) where
  app i p := ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val
  naturality {i j} φ := by
    funext p
    exact indexedContextSharedTargetNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p

/-- The retained sharedTarget full-vector labels use only their same original
names and prescribed rank transports. -/
def indexedContextSharedTargetLabelsForget (A : IndexedContextInput P Q same T U)
    (K : Type u) (v : Q.Vertex) :
    (((TCctx A).sharedTarget.toRankedLabels (TCctx A).rank_map v).vectors K) ⟶
      ((T.sharedTarget.toRankedLabels T.rank_map v).vectors K) :=
  RankedLabels.mapVectors _ _
    (indexedContextSharedTargetNamesForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v)
    (fun i p => by
      change rankAtShape (P i) Q (same i) v
          (sharedTargetSort (P i) Q (same i) v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) =
        rankAtShape (Cctx i) Q (same i) v (sharedTargetSort (Cctx i) Q (same i) v p)
      exact (congrArg (rankAtShape (P i) Q (same i) v)
        (contextSharedTargetSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)).symm.trans
          (congrFun (contextRankAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) _).symm) K

/-- Forget the retained fixed name using its actual original correspondence.
No map of full state vectors is part of the input data. -/
def indexedContextFixedNamesForget (A : IndexedContextInput P Q same T U) (v : Q.Vertex) :
    ((TCctx A).fixed.toFunctor v) ⟶ (T.fixed.toFunctor v) where
  app i p := ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p)
  naturality {i j} φ := by
    funext p
    exact indexedContextFixedNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport φ v p

/-- The retained fixed full-vector labels use only their same original
names and prescribed rank transports. -/
def indexedContextFixedLabelsForget (A : IndexedContextInput P Q same T U)
    (K : Type u) (v : Q.Vertex) :
    (((TCctx A).fixed.toRankedLabels (TCctx A).rank_map v).vectors K) ⟶
      ((T.fixed.toRankedLabels T.rank_map v).vectors K) :=
  RankedLabels.mapVectors _ _
    (indexedContextFixedNamesForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v)
    (fun i p => by
      change rankAtShape (P i) Q (same i) v
          (fixedSort (P i) Q (same i) v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p)) =
        rankAtShape (Cctx i) Q (same i) v (fixedSort (Cctx i) Q (same i) v p)
      exact (congrArg (rankAtShape (P i) Q (same i) v)
        (contextFixedSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)).symm.trans
          (congrFun (contextRankAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) _).symm) K

/-- Independent parameter labels use their same retained original names;
their actual values are read from the original whole diagram separately. -/
def indexedContextParameterNamesForget (A : IndexedContextInput P Q same T U) (v : Q.Vertex) :
    ((TCctx A).parameter.toFunctor v) ⟶ (T.parameter.toFunctor v) where
  app i p := ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val
  naturality {i j} φ := by
    funext p
    exact indexedContextParameterNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R]
  (K : Type u) [CommRing K] [Algebra R K]

/-- Whole model equality transport does not alter any original vector
component, even when its sort and prescribed-rank types are re-presented. -/
theorem eqToHom_vector_heq {X Y : TotalCategory (polynomialTotalSemantics R)}
    (same : X = Y) (p : Points K X) : HEq (map K (eqToHom same) p).2 p.2 := by
  cases same
  change HEq (map (R := R) K (𝟙 X) p).2 p.2
  exact congr_arg_heq (fun q : Points K X => q.2)
    (congrFun (map_id (R := R) K X) p)

end SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

variable (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- The retained marked sort is its same original name after the actual
whole model presentation changes. -/
theorem diagramContextPointsForgetAtShape_sort
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : S.Vertex)
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape Cspec S same
        (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D) v)) :
    (diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport S same D K v p).1 =
      contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same v p.1 := by
  cases same
  dsimp only [diagramContextPointsForgetAtShape, Function.comp_apply]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  rfl

/-- Forgetting retained-name witnesses preserves each full marked vector,
with all actual rank equality transports still present in its type. -/
theorem diagramContextPointsForgetAtShape_vector_heq
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (D : SemanticDiagram P R) (K : Type u) [CommRing K] [Algebra R K] (v : S.Vertex)
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape Cspec S same
        (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport D) v)) :
    HEq (diagramContextPointsForgetAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport S same D K v p).2 p.2 := by
  dsimp only [diagramContextPointsForgetAtShape, Function.comp_apply]
  exact (PolynomialIndexedPoints.eqToHom_vector_heq K _ _).trans
    (PolynomialIndexedPoints.eqToHom_vector_heq K _ p)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- The actual retained sharedSource marked point reads the same original
point with its whole original vector argument, on every coefficient algebra. -/
theorem indexedContextSharedSource_point (A : IndexedContextInput P Q same T U)
    (D : IndexedSemanticDiagram P (R := R)) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) (p : (((TCctx A).nativeData (R := R)).sharedSource.labels K v).obj D.1) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v
      (((TCctx A).nativeData (R := R)).sharedSource.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p) =
      ((Norig).sharedSource.point D.1 D.2 K v
        ((indexedContextSharedSourceLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)) := by
  refine Sigma.ext ?_ ?_
  · exact (diagramContextPointsForgetAtShape_sort (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K v
      (((TCctx A).nativeData (R := R)).sharedSource.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p)).trans
        (contextSharedSourceSortAtShape (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) v p.1)
  · have left : HEq (((TCctx A).nativeData (R := R)).sharedSource.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p).2 p.2 := cast_heq _ p.2
    have right : HEq ((Norig).sharedSource.point D.1 D.2 K v
        ((indexedContextSharedSourceLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)).2 p.2 :=
      (cast_heq _ _).trans (cast_heq _ p.2)
    exact ((diagramContextPointsForgetAtShape_vector_heq (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K v
      (((TCctx A).nativeData (R := R)).sharedSource.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p)).trans left).trans right.symm

/-- The actual retained sharedTarget marked point reads the same original
point with its whole original vector argument, on every coefficient algebra. -/
theorem indexedContextSharedTarget_point (A : IndexedContextInput P Q same T U)
    (D : IndexedSemanticDiagram P (R := R)) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) (p : (((TCctx A).nativeData (R := R)).sharedTarget.labels K v).obj D.1) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v
      (((TCctx A).nativeData (R := R)).sharedTarget.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p) =
      ((Norig).sharedTarget.point D.1 D.2 K v
        ((indexedContextSharedTargetLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)) := by
  refine Sigma.ext ?_ ?_
  · exact (diagramContextPointsForgetAtShape_sort (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K v
      (((TCctx A).nativeData (R := R)).sharedTarget.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p)).trans
        (contextSharedTargetSortAtShape (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) v p.1)
  · have left : HEq (((TCctx A).nativeData (R := R)).sharedTarget.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p).2 p.2 := cast_heq _ p.2
    have right : HEq ((Norig).sharedTarget.point D.1 D.2 K v
        ((indexedContextSharedTargetLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)).2 p.2 :=
      (cast_heq _ _).trans (cast_heq _ p.2)
    exact ((diagramContextPointsForgetAtShape_vector_heq (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K v
      (((TCctx A).nativeData (R := R)).sharedTarget.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p)).trans left).trans right.symm

/-- The actual retained fixed marked point reads the same original
point with its whole original vector argument, on every coefficient algebra. -/
theorem indexedContextFixed_point (A : IndexedContextInput P Q same T U)
    (D : IndexedSemanticDiagram P (R := R)) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) (p : (((TCctx A).nativeData (R := R)).fixed.labels K v).obj D.1) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v
      (((TCctx A).nativeData (R := R)).fixed.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p) =
      ((Norig).fixed.point D.1 D.2 K v
        ((indexedContextFixedLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)) := by
  refine Sigma.ext ?_ ?_
  · exact (diagramContextPointsForgetAtShape_sort (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K v
      (((TCctx A).nativeData (R := R)).fixed.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p)).trans
        (contextFixedSortAtShape (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) v p.1)
  · have left : HEq (((TCctx A).nativeData (R := R)).fixed.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p).2 p.2 := cast_heq _ p.2
    have right : HEq ((Norig).fixed.point D.1 D.2 K v
        ((indexedContextFixedLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)).2 p.2 :=
      (cast_heq _ _).trans (cast_heq _ p.2)
    exact ((diagramContextPointsForgetAtShape_vector_heq (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) D.2 K v
      (((TCctx A).nativeData (R := R)).fixed.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p)).trans left).trans right.symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Every retained independent parameter has exactly its original value
on every algebra; it is not replaced by a value fixed in advance. -/
theorem indexedContextParameter_point (A : IndexedContextInput P Q same T U)
    (D : IndexedSemanticDiagram P (R := R)) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) (p : (((TCctx A).nativeData (R := R)).parameter.labels K v).obj D.1) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v
      (((TCctx A).nativeData (R := R)).parameter.point D.1
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 K v p) =
      (Norig).parameter.point D.1 D.2 K v
        ((indexedContextParameterNamesForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).app D.1 p) := by
  have shapeEq := same D.1
  cases shapeEq
  rcases p with ⟨⟨p,kept⟩,atVertex⟩
  subst v
  dsimp only [indexedContextPointsForget, Function.comp_apply]
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Every original simultaneous native comparison restricts to the actual
supported finite family. All vertex Isos, all original edges, shared source
and target occurrences, fixed blocks and independent parameters are proved
from their original data and retained-tree support. -/
def indexedContextComparison (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : PolynomialIndexedNativeComparisons.Comparison Torig Norig D E) :
    PolynomialIndexedNativeComparisons.Comparison (TCctx A).theory.toTheoryIndex
      ((TCctx A).nativeData (R := R))
      (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D)
      (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E) where
  index := a.index
  vertexIso := indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a
  vertex_base := indexedContextVertexIso_base P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a
  square := indexedContextVertexIso_square P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a
  shared_source K _ _ v p := by
    apply indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v
    dsimp only [PolynomialIndexedPoints.functor]
    rw [indexedContextVertexIso_points]
    have sourceMark := indexedContextSharedSource_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D K v p
    have targetMark := indexedContextSharedSource_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E K v
      ((((TCctx A).nativeData (R := R)).sharedSource.labels K v).map a.index p)
    dsimp only [indexedContextObject] at sourceMark targetMark ⊢
    rw [sourceMark, targetMark]
    exact (a.shared_source K v ((indexedContextSharedSourceLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)).trans
      (congrArg ((Norig).sharedSource.point E.1 E.2 K v)
        (congrFun ((indexedContextSharedSourceLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).naturality a.index) p).symm)
  shared_target K _ _ v p := by
    apply indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v
    dsimp only [PolynomialIndexedPoints.functor]
    rw [indexedContextVertexIso_points]
    have sourceMark := indexedContextSharedTarget_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D K v p
    have targetMark := indexedContextSharedTarget_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E K v
      ((((TCctx A).nativeData (R := R)).sharedTarget.labels K v).map a.index p)
    dsimp only [indexedContextObject] at sourceMark targetMark ⊢
    rw [sourceMark, targetMark]
    exact (a.shared_target K v ((indexedContextSharedTargetLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)).trans
      (congrArg ((Norig).sharedTarget.point E.1 E.2 K v)
        (congrFun ((indexedContextSharedTargetLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).naturality a.index) p).symm)
  fixed K _ _ v p := by
    apply indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v
    dsimp only [PolynomialIndexedPoints.functor]
    rw [indexedContextVertexIso_points]
    have sourceMark := indexedContextFixed_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D K v p
    have targetMark := indexedContextFixed_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E K v
      ((((TCctx A).nativeData (R := R)).fixed.labels K v).map a.index p)
    dsimp only [indexedContextObject] at sourceMark targetMark ⊢
    rw [sourceMark, targetMark]
    exact (a.fixed K v ((indexedContextFixedLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).app D.1 p)).trans
      (congrArg ((Norig).fixed.point E.1 E.2 K v)
        (congrFun ((indexedContextFixedLabelsForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A K v).naturality a.index) p).symm)
  parameter K _ _ v p := by
    apply indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v
    dsimp only [PolynomialIndexedPoints.functor]
    rw [indexedContextVertexIso_points]
    have sourceMark := indexedContextParameter_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A D K v p
    have targetMark := indexedContextParameter_point P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E K v
      ((((TCctx A).nativeData (R := R)).parameter.labels K v).map a.index p)
    dsimp only [indexedContextObject] at sourceMark targetMark ⊢
    rw [sourceMark, targetMark]
    exact (a.parameter K v ((indexedContextParameterNamesForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).app D.1 p)).trans
      (congrArg ((Norig).parameter.point E.1 E.2 K v)
        (congrFun ((indexedContextParameterNamesForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).naturality a.index) p).symm)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable {R : Type u} [CommRing R] [Algebra k R]

local notation "Torig" => T.theory.toTheoryIndex
local notation "Norig" => T.nativeData (R := R)
local notation "vertexOriginal" => originalVertexFromShape P Q same

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Full supported native comparisons are determined by their original
index and by the same original points after retained-name forgetting. -/
theorem indexedContextComparison_ext (A : IndexedContextInput P Q same T U)
    {D E : IndexedSemanticDiagram P (R := R)}
    {a b : PolynomialIndexedNativeComparisons.Comparison (TCctx A).theory.toTheoryIndex
      ((TCctx A).nativeData (R := R))
      (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D)
      (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E)}
    (index : a.index = b.index)
    (points : ∀ (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K]
      (p : PolynomialIndexedPoints.Points K
        (totalAtShape (Cctx D.1) Q (same D.1)
          (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).2 v)),
      indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v
        (PolynomialIndexedPoints.map K (a.vertexIso v).hom p) =
      indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v
        (PolynomialIndexedPoints.map K (b.vertexIso v).hom p)) : a = b := by
  refine PolynomialIndexedNativeComparisons.Comparison.ext index ?_
  funext v
  apply Iso.ext
  apply PolynomialIndexedPoints.hom_ext
  · exact (a.vertex_base v).trans
      ((congrArg (fun φ => ((TCctx A).theory.toTheoryIndex.theory v).map φ) index).trans
        (b.vertex_base v).symm)
  · intro K inst alg
    funext p
    exact (indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport E K v) (points v K p)

/-- The actual supported finite diagram restriction is a functor on all
original cross-index native comparisons. Its identity and composition laws
are read from the same original all-K point functor, including the original
quotient and total-category coherence. -/
def indexedSemanticContextFunctor (A : IndexedContextInput P Q same T U) :
    letI : Groupoid (IndexedSemanticDiagram P (R := R)) :=
      indexedSemanticGroupoid (R := R) P Q same T
    letI : Groupoid (IndexedSemanticDiagram Cctx (R := R)) :=
      indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
    IndexedSemanticDiagram P (R := R) ⥤ IndexedSemanticDiagram Cctx (R := R) := by
  letI : Groupoid (IndexedSemanticDiagram P (R := R)) :=
    indexedSemanticGroupoid (R := R) P Q same T
  letI : Groupoid (IndexedSemanticDiagram Cctx (R := R)) :=
    indexedSemanticGroupoid (R := R) Cctx Q same (TCctx A)
  exact {
    obj := indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    map := indexedContextComparison P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
    map_id := fun D => by
      apply indexedContextComparison_ext P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
      · rfl
      · intro v K inst alg p
        change indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v
          (PolynomialIndexedPoints.map K
            (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
              (PolynomialIndexedNativeComparisons.Comparison.refl D) v).hom p) =
          indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v (PolynomialIndexedPoints.map K (𝟙 _) p)
        rw [indexedContextVertexIso_points]
        change PolynomialIndexedPoints.map K (𝟙 _)
          (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v p) =
          indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v (PolynomialIndexedPoints.map K (𝟙 _) p)
        rw [PolynomialIndexedPoints.map_id, PolynomialIndexedPoints.map_id]
        rfl
    map_comp := fun {D E F} a b => by
      apply indexedContextComparison_ext P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
      · rfl
      · intro v K inst alg p
        change indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport F K v
          (PolynomialIndexedPoints.map K
            (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
              (PolynomialIndexedNativeComparisons.Comparison.trans a b) v).hom p) =
          indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport F K v
            (PolynomialIndexedPoints.map K
              ((indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A a v).hom ≫
                (indexedContextVertexIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b v).hom) p)
        rw [indexedContextVertexIso_points]
        simp only [PolynomialIndexedPoints.map_comp, Function.comp_apply]
        rw [indexedContextVertexIso_points, indexedContextVertexIso_points]
        exact congrFun (PolynomialIndexedPoints.map_comp K (a.vertexIso v).hom (b.vertexIso v).hom)
          (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D K v p) }

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
