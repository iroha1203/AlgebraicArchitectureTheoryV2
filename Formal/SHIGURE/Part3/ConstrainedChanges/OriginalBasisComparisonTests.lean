import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # Full GL readout on the two rank-one vertices of a signed diagram

## Implementation notes

Definition 8.5 and Theorem 8.6. Use the existing integral target of the
mixed comparison. Both vertices carry the same model, so its negative
edge can also act at both vertices of a comparison over the identity.
The sign and identity thereby have exactly the same source and target.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialMixedTerminalExamples PolynomialIndexedMixedFixture
  PolynomialIndexedMixedIndex PolynomialIndexedMixedWordExample PolynomialIndexedNativeComparisons
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients SetTotalIsoExamples

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Definition 8.5. The original translation groupoid supplies the example's index. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Definition 8.5 uses the underlying category of the same index. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

/-- Definition 8.5, scalar part of the original rank-one edge.
The only input is the coefficient algebra used to evaluate the linear map. -/
private theorem minus_one_vector (K : Type) [CommRing K] [Algebra ℤ K] (x : Fin 1 → K) :
    (fun j => algebraMap ℤ K (-1) * x j) = -x := by
  funext j
  rw [map_neg, map_one, neg_one_mul, Pi.neg_apply]

/-- Definition 8.5, API lemma for the integral edge. Its fixed scalar
and identity translation come directly from `negativeChange`. -/
private theorem negative_points (K : Type) [CommRing K] [Algebra ℤ K]
    (s : Bool) (x : Fin 1 → K) :
    PolynomialIndexedPoints.map K negativeChange ⟨s, x⟩ = ⟨s, -x⟩ := by
  let A : NaturalModels ℤ booleanTheory := ⟨fun _ => 1, booleanNaturalModel ℤ⟩
  let i := Interpretation.identity booleanTheory
  let f := naturalChangeHomEquiv i (booleanNaturalModel ℤ) (booleanNaturalModel ℤ)
    (scalarChange i (-1 : ℤ))
  exact (PolynomialIndexedPoints.map_representative (R := ℤ) K
    (T := polynomialBooleanTheory) (U := polynomialBooleanTheory) A A i f s x).trans
      (congrArg (fun y : Fin 1 → K =>
        (⟨s, y⟩ : PolynomialIndexedPoints.Points K (booleanNaturalTotal ℤ)))
          (minus_one_vector K x))

/-- Definition 8.5, API lemma for the original sign. In the example,
the identity base is definitional and `negative_points` supplies the action.
The integral vector one detects the sign. -/
private theorem negative_involution (f : booleanNaturalTotal ℤ ⟶ booleanNaturalTotal ℤ)
    (hb : f.base = 𝟙 _) (hf : ∀ (K : Type) [CommRing K] [Algebra ℤ K]
      (s : Bool) (x : Fin 1 → K), PolynomialIndexedPoints.map K f ⟨s, x⟩ = ⟨s, -x⟩) :
    f ≫ f = 𝟙 _ ∧ f ≠ 𝟙 _ := by
  refine ⟨PolynomialIndexedPoints.hom_ext ?_ ?_, ?_⟩
  · change f.base ≫ f.base = 𝟙 _
    rw [hb, Category.id_comp]
  · intro K inst alg
    rw [PolynomialIndexedPoints.map_comp, PolynomialIndexedPoints.map_id]
    funext ⟨s, x⟩
    rw [Function.comp_apply, hf, hf, neg_neg, id_eq]
  · intro h
    have hx := hf ℤ false (fun _ => 1)
    rw [h, PolynomialIndexedPoints.map_id] at hx
    have val := congrFun (eq_of_heq (Sigma.mk.inj hx).2) (0 : Fin 1)
    change (1 : ℤ) = -1 at val
    norm_num at val

/-- Definition 8.5, API lemma for retyping an endomorphism. The
presentation equalities come from the original vertex and edge readouts. -/
private theorem involution_transport {X Y : TotalCategory (polynomialTotalSemantics ℤ)}
    (f : X ⟶ X) (g : Y ⟶ Y) (h : X = Y) (hf : HEq f g)
    (hb : g.base = 𝟙 _) (hg : g ≫ g = 𝟙 _ ∧ g ≠ 𝟙 _) :
    f.base = 𝟙 _ ∧ f ≫ f = 𝟙 _ ∧ f ≠ 𝟙 _ := by
  cases h
  cases eq_of_heq hf
  exact ⟨hb, hg⟩

/-- Definition 8.5, API lemma for the original edge. Both presentation
equalities and the scalar action are computed on the given diagram. -/
private theorem signed_edge_involution :
    let f := diagramTotalChange (diagram true) edge
    f.base = 𝟙 _ ∧ f ≫ f = 𝟙 _ ∧ f ≠ 𝟙 _ :=
  involution_transport (diagramTotalChange (diagram true) edge) negativeChange
    (diagramVertex_readout true false) negative_edge_readout rfl
    (negative_involution negativeChange rfl negative_points)

/-- Definition 8.5. The actual edge is its own inverse in the common model. -/
private def edgeSign : diagramTotalModel (diagram true) false ≅
    diagramTotalModel (diagram true) false :=
  ⟨diagramTotalChange (diagram true) edge, diagramTotalChange (diagram true) edge,
    signed_edge_involution.2.1, signed_edge_involution.2.1⟩

/-- Definition 8.5, constructor for the example. When the four label
families are empty, the edge squares and vertex bases are all the data
needed to compare the diagram to itself over the identity. -/
private def unmarkedComparison {I : Type} [Groupoid.{0} I]
    {Q : FiniteDiagramPresentation.{0}} {O : I → Type 1}
    (T : TheoryIndex (I := I) Q) (N : NativeData (R := ℤ) T O)
    (D : Σ i, O i)
    (V : ∀ v, vertex T O N.model D.1 D.2 v ≅ vertex T O N.model D.1 D.2 v)
    (base : ∀ v, (V v).hom.base = 𝟙 _)
    (square : ∀ e : Q.Edge, (V e.1).hom ≫ N.edge D.1 D.2 e =
      N.edge D.1 D.2 e ≫ (V e.2.1).hom)
    (empty : ∀ (K : Type) [CommRing K] [Algebra ℤ K] (v : Q.Vertex),
      IsEmpty ((N.sharedSource.labels K v).obj D.1) ∧
      IsEmpty ((N.sharedTarget.labels K v).obj D.1) ∧
      IsEmpty ((N.fixed.labels K v).obj D.1) ∧
      IsEmpty ((N.parameter.labels K v).obj D.1)) :
    Comparison T N D D where
  index := 𝟙 D.1
  vertexIso := V
  vertex_base v := (base v).trans ((T.theory v).map_id _).symm
  square := square
  shared_source K _ _ v p := False.elim ((empty K v).1.false p)
  shared_target K _ _ v p := False.elim ((empty K v).2.1.false p)
  fixed K _ _ v p := False.elim ((empty K v).2.2.1.false p)
  parameter K _ _ v p := False.elim ((empty K v).2.2.2.false p)

/-- Definition 8.5. Each vertex of the target represents the same
integral model and carries the sign of the given edge. -/
private def atVertex (v : shape.Vertex) :
    vertex originalIndex.theory.toTheoryIndex _ (originalIndex.nativeData (R := ℤ)).model
      true (diagram true) v ≅
    vertex originalIndex.theory.toTheoryIndex _ (originalIndex.nativeData (R := ℤ)).model
      true (diagram true) v := by
  cases v <;> exact edgeSign

local notation "N" => originalIndex.nativeData (R := ℤ)

/-- Definition 8.5. The integral edge lies over the identity at both ends. -/
private theorem signBase (v : shape.Vertex) : (atVertex v).hom.base = 𝟙 _ := by
  cases v <;> exact signed_edge_involution.1

/-- Definition 8.5, square calculation. Transport all three arrows to
one model before forming either composite. -/
private theorem sameEdgeSquare {C : Type*} [Category* C] {X Y Z : C}
    (f : X ⟶ X) (e : X ⟶ Y) (g : Y ⟶ Y) (d : Z ⟶ Z)
    (hx : X = Z) (hy : Y = Z) (hf : HEq f d) (he : HEq e d) (hg : HEq g d) :
    f ≫ e = e ≫ g := by
  subst X
  subst Y
  rw [eq_of_heq hf, eq_of_heq he, eq_of_heq hg]

/-- Definition 8.5. There is only one generating edge in this presentation. -/
private theorem uniqueEdge (e : shape.Edge) : e = edge := by
  rcases e with ⟨a, b, ⟨u, ha, hb⟩⟩
  subst a
  subst b
  cases u
  rfl

/-- Definition 8.5. Read the two actions and the generator back as the
same native sign before using the abstract square calculation. -/
private theorem signSquare (e : shape.Edge) :
    (atVertex e.1).hom ≫ (N).edge true (diagram true) e =
      (N).edge true (diagram true) e ≫ (atVertex e.2.1).hom := by
  rw [uniqueEdge e]
  exact sameEdgeSquare (atVertex false).hom ((N).edge true (diagram true) edge)
    (atVertex true).hom negativeChange (diagramVertex_readout true false)
    (diagramVertex_readout true true) negative_edge_readout
    mixedNativeComparison_negative_edge negative_edge_readout

/-- The specification in Definition 8.5 has no shared, fixed or parameter
labels on this diagram, over any integral algebra. -/
private theorem noLabels (K : Type) [CommRing K] [Algebra ℤ K] (v : shape.Vertex) :
    IsEmpty (((N).sharedSource.labels K v).obj true) ∧
    IsEmpty (((N).sharedTarget.labels K v).obj true) ∧
    IsEmpty (((N).fixed.labels K v).obj true) ∧
    IsEmpty (((N).parameter.labels K v).obj true) := by
  refine ⟨⟨fun p => ?_⟩, ⟨fun p => ?_⟩, ⟨fun p => ?_⟩, ⟨fun p => ?_⟩⟩
  · have name : SharedSourceNames (spec true) shape rfl v := p.1
    exact name.2.property
  · have name : SharedTargetNames (spec true) shape rfl v := p.1
    exact name.2.property
  · have name : FixedNames (spec true) shape rfl v := p.1
    exact Empty.elim name.1.val
  · have name : ParameterNames (spec true) shape rfl v := p
    exact Empty.elim name.val

/-- Definition 8.5, native automorphism over the identity. With all four
name families empty, only the original negative edge requires a square. -/
def simultaneousSign :
    Comparison originalIndex.theory.toTheoryIndex (N) targetDiagram targetDiagram :=
  unmarkedComparison originalIndex.theory.toTheoryIndex (N)
    targetDiagram atVertex signBase signSquare noLabels

/-- Theorem 8.6, API lemma for `originalBasis`. At fixed source, target
and translation arrow from Definition 8.5, the full GL at a vertex
determines its native map by `originalBasis_points` and native extensionality. -/
private theorem vertex_hom_eq_of_basis_eq
    {I : Type} [Groupoid.{0} I] (P : I → PolynomialDiagramSpec ℤ)
    (Q : FiniteDiagramPresentation.{0}) (same : ∀ i, (P i).shape = Q)
    (T : OriginalDiagramIndex P Q same) {D E : IndexedSemanticDiagram P (R := ℤ)}
    (a b : Comparison T.theory.toTheoryIndex (T.nativeData (R := ℤ)) D E)
    (v : Q.Vertex) (hi : a.index = b.index)
    (h : originalBasis P Q same T a v = originalBasis P Q same T b v) :
    (a.vertexIso v).hom = (b.vertexIso v).hom := by
  apply PolynomialIndexedPoints.hom_ext
  · rw [a.vertex_base, b.vertex_base, hi]
  intro K inst alg
  have lhs := originalBasis_points P Q same T a v K
  rw [hi, h] at lhs
  have maps := lhs.symm.trans (originalBasis_points P Q same T b v K)
  funext p
  obtain ⟨x, rfl⟩ := (originalPointEquiv (P D.1) Q (same D.1) K D.2 v).surjective p
  exact (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm.injective (congrFun maps x)

/-- Theorem 8.6, positive GL example. The same actual sign from
Definition 8.5 supplies both comparisons without external assumptions. -/
theorem nativeBasisFormula_sign :
    NativeBasisFormula (R := ℤ) spec shape (fun _ => rfl) originalIndex
      (i := true) (j := true) (D := diagram true) (D' := diagram true)
      (E := diagram true) (E' := diagram true) simultaneousSign simultaneousSign false := rfl

/-- Theorem 8.6, negative GL example. The two actual comparisons over
the identity have distinct readouts by the integral edge computation. -/
theorem not_nativeBasisFormula_sign_identity :
    ¬ NativeBasisFormula (R := ℤ) spec shape (fun _ => rfl) originalIndex
      (i := true) (j := true) (D := diagram true) (D' := diagram true)
      (E := diagram true) (E' := diagram true) simultaneousSign (Comparison.refl targetDiagram) false := by
  intro h
  exact signed_edge_involution.2.2 (vertex_hom_eq_of_basis_eq spec shape (fun _ => rfl)
    originalIndex (D := targetDiagram) (E := targetDiagram) simultaneousSign
    (Comparison.refl targetDiagram) false rfl h)

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedNativeExample
