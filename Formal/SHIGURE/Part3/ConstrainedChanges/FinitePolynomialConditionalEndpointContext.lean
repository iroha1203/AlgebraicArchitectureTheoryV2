import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # Supported restriction of an external polynomial endpoint identification

The fixed endpoint is presented by an actual independent original diagram
vertex. The external identification can use any prescribed supported index
representative; there is no simultaneous whole-diagram comparison condition.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

section Representative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation Q b))
  (J : Interpretation (P.theory a) (Q.theory b))
  (support : RepresentativeSupported (crossDiagramInterpretation J) U V)
  (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
  (e : diagramTotalModel D a ≅ diagramTotalModel E b)
  (base : e.hom.base = ObjectProperty.homMk (Theory.ofInterpretation J))
  (rank : Q.rank b ∘ J.onSort = P.rank a)
  (χ : (contextSelectedTotalModel D U).base ≅ (contextSelectedTotalModel E V).base)
  (χbase : χ.hom = ObjectProperty.homMk (Theory.ofInterpretation
    (crossSelectedEquationInterpretation U V support.restrictedInterpretation)))

/-- The external native identification restricts using its own original full
matrix and the supplied representative's original proof-tree support. -/
def contextExternalEndpoint :
    TotalEndpointIso (polynomialTotalSemantics R)
      (contextSelectedTotalModel D U) (contextSelectedTotalModel E V) :=
  crossContextEndpoint
    (U := U) (V := V) (I := J) (support := support) (D := D) (E := E)
    (H := crossDiagramOriginalHomEquiv J D E ⟨e.hom, base⟩) (same := rank)
    (G := polynomialEndpointMatrices (TotalEndpointIso.ofIso e)
      (originalRepresentativeEndpointRanks J D E e base rank))
    (values := fun K _ _ s x j => crossDiagramOriginalHomEquiv_endpoint_matrices
      J D E e base (originalRepresentativeEndpointRanks J D E e base rank) rank K s x j)
    χ χbase

/-- The selected external identification acts by the original whole
identification on every retained labelled state over every test algebra. -/
theorem contextExternalEndpoint_points
    (K : Type u) [CommRing K] [Algebra R K]
    (p : PolynomialIndexedPoints.Points K (contextSelectedTotalModel D U)) :
    contextPointsForget E V K
      (PolynomialIndexedPoints.map K
        (contextExternalEndpoint U V J support D E e base rank χ χbase).toHom p) =
      PolynomialIndexedPoints.map K e.hom (contextPointsForget D U K p) := by
  have points := crossContextEndpoint_points
    (U := U) (V := V) (I := J) (support := support) (D := D) (E := E)
    (H := crossDiagramOriginalHomEquiv J D E ⟨e.hom, base⟩) (same := rank)
    (G := polynomialEndpointMatrices (TotalEndpointIso.ofIso e)
      (originalRepresentativeEndpointRanks J D E e base rank))
    (values := fun K _ _ s x j => crossDiagramOriginalHomEquiv_endpoint_matrices
      J D E e base (originalRepresentativeEndpointRanks J D E e base rank) rank K s x j)
    χ χbase K p
  exact points.trans (congrArg
    (fun h => PolynomialIndexedPoints.map K h (contextPointsForget D U K p))
      (congrArg Subtype.val ((crossDiagramOriginalHomEquiv J D E).symm_apply_apply
        ⟨e.hom, base⟩)))

end Representative

section Indexed

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I]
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
local notation "vert" => originalVertexFromShape P Q same

variable (A : IndexedContextInput P Q same T U)
  {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
  (D : SemanticDiagram (P i) R) (E : SemanticDiagram (P j) R)
  (e : totalAtShape (P i) Q (same i) D v ≅ totalAtShape (P j) Q (same j) E v)
  (base : e.hom.base = (T.theory.toTheoryIndex.theory v).map φ)

/-- The supported raw index representative and rank correspondence determine
the selected external identification of the actual original model vertices. -/
def indexedContextExternalSelectedEndpoint :
    TotalEndpointIso (polynomialTotalSemantics R)
      (contextSelectedTotalModel D (U i (vert i v)))
      (contextSelectedTotalModel E (U j (vert j v))) :=
  contextExternalEndpoint (U i (vert i v)) (U j (vert j v))
    (indexedOriginalRepresentative P Q same T U A φ v)
    (A.supported.representative
      (⟨φ, 𝟙 (show Paths Q.Vertex from v)⟩ :
        (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩))
    D E (originalShapeIso (P i) (P j) Q (same i) (same j) D E v e)
    (originalShapeIso_representative_base (P i) (P j) Q (same i) (same j)
      D E v e (indexedOriginalRepresentative P Q same T U A φ v)
      (base.trans (A.index_base φ v).symm))
    (indexedOriginalRepresentativeRank P Q same T U A φ v)
    (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A φ v)
    (indexedContextTheoryIso_hom P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A φ v)

/-- The same external identification gives an isomorphism between the two
actual supported context diagram endpoints in their original shape. -/
def indexedContextExternalEndpointIso :
    totalAtShape (Cctx i) Q (same i)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport ⟨i,D⟩).2 v ≅
      totalAtShape (Cctx j) Q (same j)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport ⟨j,E⟩).2 v :=
  Iso.isoCongr
    (eqToIso (contextTotalAtShape_eq (P i) (U i) (trees i) (closed i) (fixedSorts i)
      (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) D v)).symm
    (eqToIso (contextTotalAtShape_eq (P j) (U j) (trees j) (closed j) (fixedSorts j)
      (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) E v)).symm
    (indexedContextExternalSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A φ v D E e base).toIso

/-- The external identification between actual context vertices still acts
by the original external identification on every retained labelled state. -/
theorem indexedContextExternalEndpointIso_points
    (K : Type u) [CommRing K] [Algebra R K]
    (p : PolynomialIndexedPoints.Points K
      (totalAtShape (Cctx i) Q (same i)
        (indexedContextObject P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport ⟨i,D⟩).2 v)) :
    indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport ⟨j,E⟩ K v
      (PolynomialIndexedPoints.map K
        (indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport A φ v D E e base).hom p) =
      PolynomialIndexedPoints.map K e.hom
        (indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport ⟨i,D⟩ K v p) := by
  let source := eqToIso (contextTotalAtShape_eq (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i)
    (extraSupport i) (unitSupport i) Q (same i) D v)
  let target := eqToIso (contextTotalAtShape_eq (P j) (U j) (trees j) (closed j)
    (fixedSorts j) (fixedTotals j) (fixedQuantities j)
    (extraSupport j) (unitSupport j) Q (same j) E v)
  have first := congrArg
    (fun t : PolynomialIndexedPoints.Points K (contextSelectedTotalModel E (U j (vert j v))) =>
      PolynomialIndexedPoints.map K (eqToHom (originalTotalAtShape_eq (P j) Q (same j) E v).symm)
        (contextPointsForget E (U j (vert j v)) K t))
    (PolynomialIndexedPoints.isoCongr_points K source target
      (indexedContextExternalSelectedEndpoint P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A φ v D E e base).toIso p)
  have second := congrArg
    (PolynomialIndexedPoints.map K (eqToHom (originalTotalAtShape_eq (P j) Q (same j) E v).symm))
    (contextExternalEndpoint_points (U i (vert i v)) (U j (vert j v))
      (indexedOriginalRepresentative P Q same T U A φ v)
      (A.supported.representative
        (⟨φ, 𝟙 (show Paths Q.Vertex from v)⟩ :
          (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩))
      D E (originalShapeIso (P i) (P j) Q (same i) (same j) D E v e)
      (originalShapeIso_representative_base (P i) (P j) Q (same i) (same j)
        D E v e (indexedOriginalRepresentative P Q same T U A φ v)
        (base.trans (A.index_base φ v).symm))
      (indexedOriginalRepresentativeRank P Q same T U A φ v)
      (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport A φ v)
      (indexedContextTheoryIso_hom P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport A φ v)
      K (PolynomialIndexedPoints.map K source.hom p))
  have third := PolynomialIndexedPoints.isoCongr_points K
    (eqToIso (originalTotalAtShape_eq (P i) Q (same i) D v)).symm
    (eqToIso (originalTotalAtShape_eq (P j) Q (same j) E v)).symm e
    (contextPointsForget D (U i (vert i v)) K (PolynomialIndexedPoints.map K source.hom p))
  exact first.trans (second.trans third)

/-- The external identification has the prescribed supported quotient base
after both endpoint presentation transports. -/
theorem indexedContextExternalEndpointIso_base :
    (indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A φ v D E e base).hom.base =
      (indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A).map φ v := by
  dsimp only [indexedContextExternalEndpointIso]
  rw [polynomialTotalIsoCongr_base]
  change eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i)
      (extraSupport i) (unitSupport i) Q (same i) v) ≫
    (indexedContextTheoryIso P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A φ v).hom ≫
      eqToHom (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j)
        (extraSupport j) (unitSupport j) Q (same j) v).symm = _
  dsimp only [indexedContextTheoryIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    eqToIso.inv, Functor.mapIso_hom, asIso_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

local notation "ctxIso" => indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport A
local notation "ctxVertex" => indexedContextVertexIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport A
local notation "ctxForget" => indexedContextPointsForget P Q same U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxTheory" => indexedContextOriginalTheoryIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A

local notation "rawRep" => indexedOriginalRepresentative P Q same T U A

/-- An authored comparison of original representatives identifies their
derived quotient bases when its two original derivation trees are supported. -/
theorem indexedContextTheoryMap_eq_of_supportedComparison
    {f g : i ⟶ j} (v : Q.Vertex)
    (witness : ComparisonWitness
      (crossDiagramInterpretation (rawRep f v))
      (crossDiagramInterpretation (rawRep g v)))
    (supported : ComparisonSupported witness (U i (vert i v)) (U j (vert j v))) :
    (ctxTheory).map f v = (ctxTheory).map g v := by
  have restricted := witness.restrict_equivalent
    (A.supported.representative ((indexPathVertex (I := I) Q v).map f))
    (A.supported.representative ((indexPathVertex (I := I) Q v).map g)) supported
  have middle :
      ((indexedContextTheoryData P Q same T U A).theory v).map f =
        ((indexedContextTheoryData P Q same T U A).theory v).map g := by
    apply ObjectProperty.hom_ext
    exact Quotient.sound (crossSelectedEquation_equivalent (U i (vert i v))
      (U j (vert j v)) restricted)
  change (contextTheoryOnSpecs Cctx Q same (indexedContextTheoryData P Q same T U A)
    (indexedContextTheoryObjects P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A) v).map f =
    (contextTheoryOnSpecs Cctx Q same (indexedContextTheoryData P Q same T U A)
      (indexedContextTheoryObjects P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A) v).map g
  dsimp only [contextTheoryOnSpecs]
  rw [middle]

/-- Restrict the original endpoint triangle for a whole supported comparison.
The authored original comparison of the composite and direct representatives
supplies the restricted quotient-base equation. The actual unchanged state
triangle follows from the all-algebra point readouts. -/
theorem indexedContextExternalEndpointIso_comparison
    {X Y Z : IndexedSemanticDiagram P (R := R)}
    (γ : PolynomialIndexedNativeComparisons.Comparison T.theory.toTheoryIndex
      (T.nativeData (R := R)) X Y)
    (φX : X.1 ⟶ Z.1) (φY : Y.1 ⟶ Z.1)
    (v : Q.Vertex)
    (αX : totalAtShape (P X.1) Q (same X.1) X.2 v ≅ totalAtShape (P Z.1) Q (same Z.1) Z.2 v)
    (αY : totalAtShape (P Y.1) Q (same Y.1) Y.2 v ≅ totalAtShape (P Z.1) Q (same Z.1) Z.2 v)
    (baseX : αX.hom.base = (T.theory.toTheoryIndex.theory v).map φX)
    (baseY : αY.hom.base = (T.theory.toTheoryIndex.theory v).map φY)
    (witness : ComparisonWitness
      (crossDiagramInterpretation (rawRep (γ.index ≫ φY) v))
      (crossDiagramInterpretation (rawRep φX v)))
    (supported : ComparisonSupported witness (U X.1 (vert X.1 v)) (U Z.1 (vert Z.1 v)))
    (original : (γ.vertexIso v).hom ≫ αY.hom = αX.hom) :
    (ctxVertex γ v).hom ≫ (ctxIso φY v Y.2 Z.2 αY baseY).hom =
      (ctxIso φX v X.2 Z.2 αX baseX).hom := by
  apply PolynomialIndexedPoints.hom_ext
  · change (ctxVertex γ v).hom.base ≫ (ctxIso φY v Y.2 Z.2 αY baseY).hom.base =
      (ctxIso φX v X.2 Z.2 αX baseX).hom.base
    rw [indexedContextVertexIso_base, indexedContextExternalEndpointIso_base,
      indexedContextExternalEndpointIso_base, ← (ctxTheory).map_comp]
    exact indexedContextTheoryMap_eq_of_supportedComparison P Q same T U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A v witness supported
  · intro K _ _
    funext p
    apply indexedContextPointsForget_injective P Q same U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport Z K v
    simp only [PolynomialIndexedPoints.map_comp, Function.comp_apply]
    rw [indexedContextExternalEndpointIso_points, indexedContextVertexIso_points,
      indexedContextExternalEndpointIso_points]
    exact (congrFun (PolynomialIndexedPoints.map_comp K (γ.vertexIso v).hom αY.hom)
      (ctxForget X K v p)).symm.trans
        (congrArg (fun h => PolynomialIndexedPoints.map K h (ctxForget X K v p)) original)

end Indexed

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
