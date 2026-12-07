import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Groupoid.Discrete
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Mathlib.CategoryTheory.Products.Basic

/-! # Supported contexts for original indexed polynomial diagrams

Retype the selected interpretations while retaining their original derivation
trees. Construct the context theory and name index from the original supported
representatives, and substitute the original arithmetic trees on that index.
The point and rank readouts connect these constructions to the original
vertex models and full state matrices.
-/

universe u
noncomputable section
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe uCross

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.CompletionCandidates

variable {k R : Type uCross} [CommRing k] [CommRing R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation Q b))

/-- Retype an original selected interpretation between independent diagram
specifications. Its complete sort map, replacement translation and every
original derivation node are preserved; only the target required-Law labels
are transported by the existing selectedEquationDerivation. -/
noncomputable def crossSelectedEquationInterpretation
    (I : Interpretation (Selected.theory U) (Selected.theory V)) :
    Interpretation (equationTheory (selectedEquation U)) (equationTheory (selectedEquation V)) where
  onSort := I.onSort
  translation := I.translation
  total f := selectedEquationDerivation V (I.total f)
  quantity q := selectedEquationDerivation V (I.quantity q)
  partialDefined p := selectedEquationDerivation V (I.partialDefined p)
  definedPartial p := selectedEquationDerivation V (I.definedPartial p)
  preserves l := by
    change Derivation (equationTheory (selectedEquation V))
      (I.translation.formula (selectedEquation U l).toLaw.input)
      (I.translation.formula (selectedEquation U l).toLaw.conclusion)
    rw [selectedEquation_toLaw U l]
    exact selectedEquationDerivation V (I.preserves l)

/-- Every original natural primitive-preserving map, including rectangular
and noninvertible maps, keeps its entire native state family across the two
independent specifications and their literal selected-Law retypings. -/
noncomputable def crossSelectedEquationChange
    (I : Interpretation (Selected.theory U) (Selected.theory V))
    {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
    {A : NaturalModel R (Selected.theory U) m} {B : NaturalModel R (Selected.theory V) n}
    (H : NaturalLinearPrimitiveChange I A B) :
    NaturalLinearPrimitiveChange (crossSelectedEquationInterpretation U V I)
      (selectedEquationModel U A) (selectedEquationModel V B) :=
  ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- Cross-spec Law retyping leaves every original all-algebra state component
and rectangular matrix unchanged. -/
theorem crossSelectedEquationChange_val
    (I : Interpretation (Selected.theory U) (Selected.theory V))
    {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
    {A : NaturalModel R (Selected.theory U) m} {B : NaturalModel R (Selected.theory V) n}
    (H : NaturalLinearPrimitiveChange I A B) :
    (crossSelectedEquationChange (R := R) U V I H).val = H.val := rfl

/-- The full original interpreted Hom and its cross-spec selected-equation
Hom are inverse correspondences. Neither generatedness, target Hom recovery
nor a completed evaluation equivalence is an input. -/
noncomputable def crossSelectedEquationChangeEquiv
    (I : Interpretation (Selected.theory U) (Selected.theory V))
    {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
    (A : NaturalModel R (Selected.theory U) m) (B : NaturalModel R (Selected.theory V) n) :
    NaturalLinearPrimitiveChange I A B ≃
      NaturalLinearPrimitiveChange (crossSelectedEquationInterpretation U V I)
        (selectedEquationModel U A) (selectedEquationModel V B) where
  toFun := crossSelectedEquationChange (R := R) U V I
  invFun H := ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The inverse correspondence recovers the same complete original natural
linear family, with proof irrelevance confined to primitive-preservation
proofs and no new choice of state map. -/
theorem crossSelectedEquationChangeEquiv_symm_val
    (I : Interpretation (Selected.theory U) (Selected.theory V))
    {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
    (A : NaturalModel R (Selected.theory U) m) (B : NaturalModel R (Selected.theory V) n)
    (H : NaturalLinearPrimitiveChange (crossSelectedEquationInterpretation U V I)
      (selectedEquationModel U A) (selectedEquationModel V B)) :
    ((crossSelectedEquationChangeEquiv (R := R) U V I A B).symm H).val = H.val := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}

/-- Keep every original replacement and inference node while naming the
required Laws of two independent original diagram specifications. -/
def crossDiagramInterpretation (I : Interpretation (P.theory a) (Q.theory b)) :
    Interpretation (diagramPresentation P a).theory (diagramPresentation Q b).theory where
  onSort := I.onSort
  translation := I.translation
  total f := diagramDerivation b (I.total f)
  quantity q := diagramDerivation b (I.quantity q)
  partialDefined p := diagramDerivation b (I.partialDefined p)
  definedPartial p := diagramDerivation b (I.definedPartial p)
  preserves l := diagramDerivation b (I.preserves l.val)

/-- An arbitrary original all-algebra primitive-preserving map keeps its
whole state family under canonical required-Law naming across indices. -/
def crossDiagramAmbientChange (I : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models a) (E.models b)) :
    NaturalLinearPrimitiveChange (crossDiagramInterpretation I)
      (diagramAmbientModel D a) (diagramAmbientModel E b) :=
  ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- Original supported proof trees restrict every original cross-index
native map to the actual selected-equation models. Neither a target map
nor a context square is an input. -/
def crossDiagramContextChange
    (U : DeclarationContext (diagramPresentation P a))
    (V : DeclarationContext (diagramPresentation Q b))
    (I : Interpretation (P.theory a) (Q.theory b))
    (support : RepresentativeSupported (crossDiagramInterpretation I) U V)
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models a) (E.models b)) :
    NaturalLinearPrimitiveChange
      (crossSelectedEquationInterpretation U V support.restrictedInterpretation)
      (selectedEquationModel U (ambientModelSelect (diagramAmbientModel D a) U))
      (selectedEquationModel V (ambientModelSelect (diagramAmbientModel E b) V)) :=
  crossSelectedEquationChange (R := R) U V support.restrictedInterpretation
    (ambientSelectedChange support (crossDiagramAmbientChange I D E H))

/-- Every retained full matrix and every all-algebra state value is the
same original component, even for rectangular or noninvertible maps. -/
theorem crossDiagramContextChange_apply
    (U : DeclarationContext (diagramPresentation P a))
    (V : DeclarationContext (diagramPresentation Q b))
    (I : Interpretation (P.theory a) (Q.theory b))
    (support : RepresentativeSupported (crossDiagramInterpretation I) U V)
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models a) (E.models b))
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (P.rank a s.val) → K) :
    (crossDiagramContextChange U V I support D E H).val.app K s x =
      H.val.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals

variable {R : Type u} [CommRing R]
  {X Y : TotalCategory (polynomialTotalSemantics R)}

/-- At a specified original quotient arrow, a whole total Hom is exactly
its original state Hom. The equality transports the same fiber value. -/
def fixedBaseStateHomEquiv (f : X.base ⟶ Y.base) :
    {h : X ⟶ Y // h.base = f} ≃
      (X.fiber ⟶ ((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y.fiber) where
  toFun h := h.property ▸ h.val.fiber
  invFun s := ⟨⟨f, s⟩, rfl⟩
  left_inv h := by
    rcases h with ⟨⟨g,s⟩,same⟩
    cases same
    rfl
  right_inv s := rfl

variable {k : Type u} [CommRing k] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}

/-- Recover every original primitive-preserving native map from an arbitrary
whole total Hom whose base is the specified original authored interpretation.
Both directions retain the entire original state, not a chosen image. -/
def crossDiagramOriginalHomEquiv
    (I : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R) :
    {h : diagramTotalModel D a ⟶ diagramTotalModel E b //
      h.base = ObjectProperty.homMk (Theory.ofInterpretation I)} ≃
        NaturalLinearPrimitiveChange I (D.models a) (E.models b) :=
  (fixedBaseStateHomEquiv (R := R) (X := diagramTotalModel D a)
    (Y := diagramTotalModel E b) (ObjectProperty.homMk (Theory.ofInterpretation I))).trans
      (naturalChangeHomEquiv I (D.models a) (E.models b)).symm

/-- A fixed original authored representative and its proof-tree supports
restrict every whole native Hom to the actual cross-index selected equations. -/
def crossDiagramContextHom
    (U : DeclarationContext (diagramPresentation P a))
    (V : DeclarationContext (diagramPresentation Q b))
    (I : Interpretation (P.theory a) (Q.theory b))
    (support : RepresentativeSupported (crossDiagramInterpretation I) U V)
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (h : {h : diagramTotalModel D a ⟶ diagramTotalModel E b //
      h.base = ObjectProperty.homMk (Theory.ofInterpretation I)}) :
    NaturalLinearPrimitiveChange
      (crossSelectedEquationInterpretation U V support.restrictedInterpretation)
      (selectedEquationModel U (ambientModelSelect (diagramAmbientModel D a) U))
      (selectedEquationModel V (ambientModelSelect (diagramAmbientModel E b) V)) :=
  crossDiagramContextChange U V I support D E (crossDiagramOriginalHomEquiv I D E h)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {A B : NaturalModel R T rank}

/-- Full GL entries whose all-algebra action is an actual original native
Hom satisfy the primitive equations by that Hom's original preservation.
This is used after supported restriction has constructed the actual Hom. -/
def ModelBasisComparison.ofHom
    (f : (⟨rank, A⟩ : NaturalModels R T) ⟶ ⟨rank, B⟩)
    (G : PolynomialBasisFamily R rank)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K]
      (s : T.signature.SortType) (x : Fin (rank s) → K),
      f.val.app K s x = G.natural.app K s x) : ModelBasisComparison A B where
  matrices := G
  total_comm K _ _ op xs := by
    have pointwise : (f.realModelHom K).hom.onSort = G.natural.app K := by
      funext s x
      exact (NaturalLinearPrimitiveChange.realModelHom_apply f K s x).trans (values K s x)
    have original := (f.realModelHom K).hom.total_comm op xs
    rw [pointwise] at original
    exact original
  quantity_comm K _ _ op xs := by
    have pointwise : (f.realModelHom K).hom.onSort = G.natural.app K := by
      funext s x
      exact (NaturalLinearPrimitiveChange.realModelHom_apply f K s x).trans (values K s x)
    have original := (f.realModelHom K).hom.quantity_comm op xs
    rw [pointwise] at original
    exact original

/-- Extracting the preserving GL does not change any entry. -/
theorem ModelBasisComparison.ofHom_matrices
    (f : (⟨rank, A⟩ : NaturalModels R T) ⟶ ⟨rank, B⟩)
    (G : PolynomialBasisFamily R rank)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K]
      (s : T.signature.SortType) (x : Fin (rank s) → K),
      f.val.app K s x = G.natural.app K s x) :
    (ModelBasisComparison.ofHom f G values).matrices = G := rfl

end SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k]
  {P Q Z : PolynomialDiagramSpec k}
  {a : P.shape.Vertex} {b : Q.shape.Vertex} {c : Z.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation Q b))
  (W : DeclarationContext (diagramPresentation Z c))

/-- Relabelling the original selected required Laws transports mutual
derivability by the same nodewise selectedEquationDerivation. -/
theorem crossSelectedEquation_equivalent
    {I J : Interpretation (Selected.theory U) (Selected.theory V)} (same : I.Equivalent J) :
    (crossSelectedEquationInterpretation U V I).Equivalent
      (crossSelectedEquationInterpretation U V J) := by
  obtain ⟨sorts, operations, relations, partials⟩ := same
  refine ⟨sorts, ?_, ?_, ?_⟩
  · intro op
    obtain ⟨⟨d⟩, ⟨e⟩⟩ := operations op
    exact ⟨⟨selectedEquationDerivation V d⟩, ⟨selectedEquationDerivation V e⟩⟩
  · intro r
    obtain ⟨⟨d⟩, ⟨e⟩⟩ := relations r
    exact ⟨⟨selectedEquationDerivation V d⟩, ⟨selectedEquationDerivation V e⟩⟩
  · intro q
    obtain ⟨⟨d⟩, ⟨e⟩⟩ := partials q
    exact ⟨⟨selectedEquationDerivation V d⟩, ⟨selectedEquationDerivation V e⟩⟩

/-- Canonical Law relabelling preserves the quotient identity without
asserting equality of separately authored proof trees. -/
theorem crossSelectedEquation_identity :
    Theory.ofInterpretation (crossSelectedEquationInterpretation U U
      (Interpretation.identity (Selected.theory U))) =
        𝟙 (equationTheory (selectedEquation U)) := by
  apply Quotient.sound
  exact Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.refl _)

/-- The original replacement programs compose unchanged across independent
specifications; only their target required-Law leaves are relabelled. -/
theorem crossSelectedEquation_comp
    (I : Interpretation (Selected.theory U) (Selected.theory V))
    (J : Interpretation (Selected.theory V) (Selected.theory W)) :
    Theory.ofInterpretation (crossSelectedEquationInterpretation U W (J.comp I)) =
      Theory.ofInterpretation (crossSelectedEquationInterpretation U V I) ≫
        Theory.ofInterpretation (crossSelectedEquationInterpretation V W J) := by
  apply Quotient.sound
  exact Interpretation.Equivalent.of_translation rfl (Translation.Equivalent.refl _)

variable {I : Type u} [Category.{u} I]
  (P : I → PolynomialDiagramSpec k) (v : (i : I) → (P i).shape.Vertex)

/-- Original representatives and their authored unit/composition comparison
trees at one vertex of the common shape. No restricted representative,
restricted equivalence, or native action is supplied. -/
structure IndexedVertexRepresentatives where
  representative {i j : I} (φ : i ⟶ j) :
    Interpretation ((P i).theory (v i)) ((P j).theory (v j))
  unit (i : I) : ComparisonWitness
    (crossDiagramInterpretation (representative (𝟙 i)))
    (Interpretation.identity (diagramPresentation (P i) (v i)).theory)
  composition {i j l : I} (φ : i ⟶ j) (ψ : j ⟶ l) : ComparisonWitness
    (crossDiagramInterpretation (representative (φ ≫ ψ)))
    ((crossDiagramInterpretation (representative ψ)).comp
      (crossDiagramInterpretation (representative φ)))

variable {P v} (D : IndexedVertexRepresentatives P v)

/-- Reuse the original chosen-representative restriction machinery. All
identifications in this one-vertex index category are its original units
and composites; mixed-edge and named-path trees are handled separately. -/
def IndexedVertexRepresentatives.chosen : ChosenInterpretations I where
  presentation i := diagramPresentation (P i) (v i)
  rep φ := crossDiagramInterpretation (D.representative φ)
  unit := D.unit
  composition := D.composition
  identificationIndex := Empty
  identificationSource a := nomatch a
  identificationTarget a := nomatch a
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

variable (U : (i : I) → DeclarationContext (diagramPresentation (P i) (v i)))

variable {U} (support : D.chosen.Closed U)

/-- The original supported vertex indices act on the literal selected
polynomial equation theories. Identity and composition are consequences of
restriction of the original authored trees, not target certificates. -/
def IndexedVertexRepresentatives.contextTheory : I ⥤ PolynomialTheory where
  obj i := ⟨equationTheory (selectedEquation (U i)), inferInstance, inferInstance⟩
  map φ := ObjectProperty.homMk (Theory.ofInterpretation
    (crossSelectedEquationInterpretation (U _) (U _)
      (support.representative φ).restrictedInterpretation))
  map_id i := by
    apply ObjectProperty.hom_ext
    have original := (D.chosen.restrict U support).unit i
    exact (Quotient.sound (crossSelectedEquation_equivalent (U i) (U i)
      original.equivalent)).trans (crossSelectedEquation_identity (U i))
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext
    have original := (D.chosen.restrict U support).composition φ ψ
    exact (Quotient.sound (crossSelectedEquation_equivalent (U _) (U _)
      original.equivalent)).trans (crossSelectedEquation_comp (U _) (U _) (U _)
        (support.representative φ).restrictedInterpretation
        (support.representative ψ).restrictedInterpretation)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons

variable {I : Type u} [Groupoid.{u} I] (Q : FiniteDiagramPresentation.{u})

/-- Keep one original vertex while moving only its original translation
index. This is an inclusion in the product of original indices and paths. -/
def indexPathVertex (v : Q.Vertex) : I ⥤ I × Paths Q.Vertex where
  obj i := ⟨i, v⟩
  map φ := ⟨φ, 𝟙 (show Paths Q.Vertex from v)⟩
  map_id _ := rfl
  map_comp _ _ := by
    apply Prod.ext
    · rfl
    · exact (Category.id_comp _).symm

/-- Any original generator is the natural transformation between those
vertex inclusions; its naturality is equality of the same product arrow. -/
def indexPathEdge (e : Q.Edge) : indexPathVertex (I := I) Q e.1 ⟶
    indexPathVertex (I := I) Q e.2.1 where
  app i := ⟨𝟙 i, e.2.2.toPath⟩
  naturality {_i _j} φ := by
    apply Prod.ext
    · exact (Category.comp_id φ).trans (Category.id_comp φ).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The original chosen-theory functor on index and path pairs determines
all vertex theory functors and all mixed generator squares simultaneously.
The final context consumer applies this to restriction of original trees. -/
def productContextTheoryIndex (F : I × Paths Q.Vertex ⥤ PolynomialTheory.{u}) :
    TheoryIndex (I := I) Q where
  theory v := indexPathVertex (I := I) Q v ⋙ F
  edgeTheory e := CategoryTheory.Functor.whiskerRight (indexPathEdge (I := I) Q e) F

/-- The mixed square is the map of one and the same original product arrow,
so it uses the original chosen composition trees through F.map_comp. -/
theorem productContextTheoryIndex_square
    (F : I × Paths Q.Vertex ⥤ PolynomialTheory.{u})
    {i j : I} (φ : i ⟶ j) (e : Q.Edge) :
    ((productContextTheoryIndex Q F).theory e.1).map φ ≫
        ((productContextTheoryIndex Q F).edgeTheory e).app j =
      ((productContextTheoryIndex Q F).edgeTheory e).app i ≫
        ((productContextTheoryIndex Q F).theory e.2.1).map φ :=
  ((productContextTheoryIndex Q F).edgeTheory e).naturality φ

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q)

/-- The common-shape label is the same original vertex of its actual Pi. -/
def originalVertexFromShape (i : I) (v : Q.Vertex) : (P i).shape.Vertex :=
  cast (congrArg FiniteDiagramPresentation.Vertex (same i).symm) v

/-- The original polynomial input at each pair of an original index and path
vertex. No completed model or native action is part of this data. -/
abbrev indexedPathSpecs : I × Paths Q.Vertex → PolynomialDiagramSpec k := fun x => P x.1

/-- The original vertex at a product object is transported only along the
specified common-shape equality. -/
def indexedPathVertex (x : I × Paths Q.Vertex) :
    (indexedPathSpecs P Q x).shape.Vertex := originalVertexFromShape P Q same x.1 x.2

/-- The exact original contexts at all product objects retain their original
declaration presentations, including every original required Law. -/
def indexedPathContexts
    (U : (i : I) → (v : (P i).shape.Vertex) →
      DeclarationContext (diagramPresentation (P i) v))
    (x : I × Paths Q.Vertex) :
    DeclarationContext (diagramPresentation (indexedPathSpecs P Q x)
      (indexedPathVertex P Q same x)) := U x.1 (indexedPathVertex P Q same x)

variable
  (D : IndexedVertexRepresentatives (indexedPathSpecs P Q) (indexedPathVertex P Q same))
  (U : (i : I) → (v : (P i).shape.Vertex) →
    DeclarationContext (diagramPresentation (P i) v))
  (support : D.chosen.Closed (indexedPathContexts P Q same U))

/-- At every original Pi, the original index/path representatives and their
original tree supports construct the complete restricted theory index. Mixed
squares follow from the same original chosen compositions on the product. -/
def indexedOriginalContextTheoryIndex : TheoryIndex (I := I) Q :=
  productContextTheoryIndex Q (D.contextTheory support)

/-- The constructed theory at each original index and vertex is the actual
selected equation theory of that same original Pi context. -/
theorem indexedOriginalContextTheoryIndex_obj (i : I) (v : Q.Vertex) :
    (((indexedOriginalContextTheoryIndex P Q same D U support).theory v).obj i).obj =
      equationTheory (selectedEquation (U i (originalVertexFromShape P Q same i v))) := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R]
  {X Y : TotalCategory (polynomialTotalSemantics R)}

/-- The original base and all original labelled-vector maps determine the
whole native Hom. No injectivity of an arbitrary single algebra is assumed. -/
theorem hom_ext {f g : X ⟶ Y} (base : f.base = g.base)
    (points : ∀ (K : Type u) [CommRing K] [Algebra R K], map K f = map K g) : f = g := by
  rcases f with ⟨f,s⟩
  rcases g with ⟨g,t⟩
  cases base
  apply congrArg (fun h : X.fiber ⟶
    ((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y.fiber => (⟨f,h⟩ : X ⟶ Y))
  apply Subtype.ext
  apply NaturalLinearStateFamily.ext
  intro K inst alg q x
  have point := congrFun (points K) ⟨q,x⟩
  have vector := eq_of_heq (Sigma.mk.inj point).2
  exact (cast_bijective (congrArg (fun n => Fin n → K)
    (congrFun (pullback_rank f Y.fiber) q))).injective vector

end SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}

/-- The actual selected equation-model vertex of the same independent
original diagram, before forgetting its retained declarations. -/
def contextSelectedTotalModel (D : SemanticDiagram P R)
    (U : DeclarationContext (diagramPresentation P a)) :
    TotalCategory (polynomialTotalSemantics R) :=
  ⟨⟨equationTheory (selectedEquation U), inferInstance, inferInstance⟩,
    ⟨P.rank a ∘ Subtype.val,
      selectedEquationModel U (ambientModelSelect (diagramAmbientModel D a) U)⟩⟩

/-- Forget only the retention witnesses of a selected sort. Every component
of its original state vector remains present. -/
def contextPointsForget (D : SemanticDiagram P R)
    (U : DeclarationContext (diagramPresentation P a))
    (K : Type u) [CommRing K] [Algebra R K] :
    PolynomialIndexedPoints.Points K (contextSelectedTotalModel D U) →
      PolynomialIndexedPoints.Points K (diagramTotalModel D a)
  | ⟨s,x⟩ => ⟨s.val,x⟩

/-- Forgetting a retained declaration witness never identifies distinct
original selected labelled vectors. -/
theorem contextPointsForget_injective (D : SemanticDiagram P R)
    (U : DeclarationContext (diagramPresentation P a))
    (K : Type u) [CommRing K] [Algebra R K] :
    Function.Injective (contextPointsForget D U K) := by
  intro ⟨s,x⟩ ⟨t,y⟩ same
  have sorts : s = t := Subtype.ext (congrArg Sigma.fst same)
  cases sorts
  exact congrArg (fun z => (⟨s,z⟩ : PolynomialIndexedPoints.Points K
    (contextSelectedTotalModel D U))) (eq_of_heq (Sigma.mk.inj same).2)

/-- The same arbitrary original H gives its actual total arrow after
supported context restriction and cross-spec selected-Law relabelling. -/
def crossDiagramContextTotalHom
    (U : DeclarationContext (diagramPresentation P a))
    (V : DeclarationContext (diagramPresentation Q b))
    (I : Interpretation (P.theory a) (Q.theory b))
    (support : RepresentativeSupported (crossDiagramInterpretation I) U V)
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models a) (E.models b)) :
    contextSelectedTotalModel D U ⟶ contextSelectedTotalModel E V :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation
      (crossSelectedEquationInterpretation U V support.restrictedInterpretation)),
    naturalChangeHomEquiv _ _ _ (crossDiagramContextChange U V I support D E H)⟩

/-- The complete selected total-point map is the same original H on each
retained source sort; all original α and rank transports are retained. -/
theorem crossDiagramContextTotalHom_points
    (U : DeclarationContext (diagramPresentation P a))
    (V : DeclarationContext (diagramPresentation Q b))
    (I : Interpretation (P.theory a) (Q.theory b))
    (support : RepresentativeSupported (crossDiagramInterpretation I) U V)
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models a) (E.models b))
    (K : Type u) [CommRing K] [Algebra R K]
    (p : PolynomialIndexedPoints.Points K (contextSelectedTotalModel D U)) :
    contextPointsForget E V K
        (PolynomialIndexedPoints.map K (crossDiagramContextTotalHom U V I support D E H) p) =
      PolynomialIndexedPoints.map K
        (X := diagramTotalModel D a) (Y := diagramTotalModel E b)
        ⟨ObjectProperty.homMk (Theory.ofInterpretation I), naturalChangeHomEquiv I _ _ H⟩
        (contextPointsForget D U K p) := by
  rcases p with ⟨s,x⟩
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : T.signature.SortType → ℕ}
  (A : NaturalModel R T m) (B : NaturalModels R T) (same : B.1 = m)

/-- Normalize an arbitrary original all-algebra Hom at the originally given
rank equality, without deriving rank equality from module invertibility. -/
def homAtRank (f : (⟨m,A⟩ : NaturalModels R T) ⟶ B) :
    (⟨m,A⟩ : NaturalModels R T) ⟶ ⟨m,modelAtRank B m same⟩ :=
  f ≫ eqToHom (modelAtRank_sigma B m same).symm

/-- Whole rank normalization reads the same original rectangular map using
its exact inverse Fin cast. -/
theorem homAtRank_apply (f : (⟨m,A⟩ : NaturalModels R T) ⟶ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (m s) → K) (j : Fin (m s)) :
    (homAtRank A B same f).val.app K s x j =
      f.val.app K s x (Fin.cast (congrFun same s).symm j) := by
  cases same
  simp only [homAtRank, NaturalModels.comp_apply, NaturalModels.eqToHom_apply, cast_eq, Fin.cast_eq_self]

/-- The preserving GL family is derived from an actual original Hom and its
full matrix readout. Primitive preservation is inherited from the original
Hom, rather than supplied as a completed target-comparison condition. -/
def basisOfRankHom (f : (⟨m,A⟩ : NaturalModels R T) ⟶ B)
    (G : PolynomialBasisFamily R m)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K]
      (s : T.signature.SortType) (x : Fin (m s) → K) (j : Fin (m s)),
      G.natural.app K s x j = f.val.app K s x (Fin.cast (congrFun same s).symm j)) :
    ModelBasisComparison A (modelAtRank B m same) :=
  ModelBasisComparison.ofHom (homAtRank A B same f) G (fun K _ _ s x => by
    funext j
    exact (homAtRank_apply A B same f K s x j).trans (values K s x j).symm)

/-- Full GL invertibility extends that same actual preserving Hom to a
whole native model Iso with its original forward state map. -/
def isoOfRankHom (f : (⟨m,A⟩ : NaturalModels R T) ⟶ B)
    (G : PolynomialBasisFamily R m)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K]
      (s : T.signature.SortType) (x : Fin (m s) → K) (j : Fin (m s)),
      G.natural.app K s x j = f.val.app K s x (Fin.cast (congrFun same s).symm j)) :
    (⟨m,A⟩ : NaturalModels R T) ≅ B :=
  (nativeAtRankIsoEquiv (A := ⟨m,A⟩) (B := B) same).symm
    (basisOfRankHom A B same f G values).toNative

/-- The extension returns the same complete original Hom, not only a
matrix or a Hom chosen from a separate semantic image. -/
theorem isoOfRankHom_hom (f : (⟨m,A⟩ : NaturalModels R T) ⟶ B)
    (G : PolynomialBasisFamily R m)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K]
      (s : T.signature.SortType) (x : Fin (m s) → K) (j : Fin (m s)),
      G.natural.app K s x j = f.val.app K s x (Fin.cast (congrFun same s).symm j)) :
    (isoOfRankHom A B same f G values).hom = f := by
  cases same
  apply NaturalModels.hom_ext
  intro K inst alg s x
  funext j
  change G.natural.app K s x j = f.val.app K s x j
  exact values K s x j

end SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

open CategoryTheory PolynomialRealizations

variable {I : Type u} [Groupoid.{u} I] {Q : SemanticChanges.CompletionCandidates.FiniteDiagramPresentation.{u}}
  (T : TheoryIndex (I := I) Q)

/-- Extend exactly the original finite generator natural transformations
by the existing free path functor. No completed product action is input. -/
def originalTheoryPathFunctor : Paths Q.Vertex ⥤ (I ⥤ PolynomialTheory.{u}) :=
  Paths.lift {
    obj := T.theory
    map {a b} e := T.edgeTheory ⟨a,b,e⟩ }

/-- The original T and original finite Pi generators construct the theory
functor on index/path pairs. Original chosen representatives represent this
fixed action; they do not supply an arbitrary additional functor body. -/
def originalProductTheoryFunctor : I × Paths Q.Vertex ⥤ PolynomialTheory.{u} :=
  CategoryTheory.Functor.uncurry.obj (originalTheoryPathFunctor T).flip

/-- Every original vertex at every original index is retained literally. -/
theorem originalProductTheoryFunctor_obj (i : I) (v : Q.Vertex) :
    (originalProductTheoryFunctor T).obj ⟨i,v⟩ = (T.theory v).obj i := rfl

/-- Moving only the original index is the same original T arrow. -/
theorem originalProductTheoryFunctor_index {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    (originalProductTheoryFunctor T).map
      (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ : (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩) = (T.theory v).map φ := by
  change (T.theory v).map φ ≫ ((originalTheoryPathFunctor T).map (𝟙 _)).app j = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Moving along one generator is the same original finite edge theory map. -/
theorem originalProductTheoryFunctor_edge (i : I) (e : Q.Edge) :
    (originalProductTheoryFunctor T).map
      (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩) = (T.edgeTheory e).app i := by
  change (T.theory e.1).map (𝟙 i) ≫
    ((originalTheoryPathFunctor T).map e.2.2.toPath).app i = _
  rw [(T.theory e.1).map_id]
  change 𝟙 _ ≫ ((Paths.lift {obj := T.theory, map := fun e => T.edgeTheory ⟨_,_,e⟩}).map
    e.2.2.toPath).app i = _
  rw [Paths.lift_toPath, Category.id_comp]

end SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory

variable {I : Type u} [Category.{u} I]

/-- Restrict original declaration names to their original retained subsets.
The only new hypothesis reads retention of original names under original φ;
there is no full-vector action or completed state condition as input. -/
def retainedNameFunctor (F : I ⥤ Type u) (kept : (i : I) → Set (F.obj i))
    (preserves : ∀ {i j : I} (φ : i ⟶ j) (p : F.obj i),
      p ∈ kept i → F.map φ p ∈ kept j) : I ⥤ Type u where
  obj i := {p : F.obj i // p ∈ kept i}
  map φ p := ⟨F.map φ p.val, preserves φ p.val p.property⟩
  map_id i := by
    funext p
    apply Subtype.ext
    exact congrFun (F.map_id i) p.val
  map_comp φ ψ := by
    funext p
    apply Subtype.ext
    exact congrFun (F.map_comp φ ψ) p.val

/-- Literal retained-name presentations may use equivalent subtype layouts.
Transport only those names, preserving their original functor action. -/
def equivalentNameFunctor (F : I ⥤ Type u) (Name : I → Type u)
    (names : (i : I) → F.obj i ≃ Name i) : I ⥤ Type u where
  obj := Name
  map {i j} φ p := names j (F.map φ ((names i).symm p))
  map_id i := by
    funext p
    rw [F.map_id]
    exact (names i).apply_symm_apply p
  map_comp {i j l} φ ψ := by
    funext p
    rw [F.map_comp]
    exact congrArg (fun q => names l (F.map ψ q))
      ((names j).symm_apply_apply (F.map φ ((names i).symm p))).symm

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆
    retainedDiagramCoordinates P U)

local notation "Cspec" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Shared-source labels of the actual supported input are exactly the
original occurrence names whose original source sort is retained. -/
def contextSharedSourceNamesEquiv (v : P.shape.Vertex) :
    SharedSourceNames Cspec P.shape rfl v ≃
      {p : SharedSourceNames P P.shape rfl v //
        Declaration.sort p.2.val ∈ (U p.1.val.1).declarations} where
  toFun p := ⟨⟨p.1, ⟨p.2.val.val, p.2.property⟩⟩, p.2.val.property⟩
  invFun p := ⟨p.val.1, ⟨⟨p.val.2.val, p.property⟩, p.val.2.property⟩⟩
  left_inv p := by rcases p with ⟨e, ⟨⟨s, hs⟩, shared⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨e, ⟨s, shared⟩⟩, hs⟩; rfl

/-- Shared-target occurrence labels retain the same source declaration as
the original edge, rather than selecting an unrelated target marking. -/
def contextSharedTargetNamesEquiv (v : P.shape.Vertex) :
    SharedTargetNames Cspec P.shape rfl v ≃
      {p : SharedTargetNames P P.shape rfl v //
        Declaration.sort p.2.val ∈ (U p.1.val.1).declarations} where
  toFun p := ⟨⟨p.1, ⟨p.2.val.val, p.2.property⟩⟩, p.2.val.property⟩
  invFun p := ⟨p.val.1, ⟨⟨p.val.2.val, p.property⟩, p.val.2.property⟩⟩
  left_inv p := by rcases p with ⟨e, ⟨⟨s, hs⟩, shared⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨e, ⟨s, shared⟩⟩, hs⟩; rfl

/-- Every original fixed-block name and every fixed-signature sort remains
present, by the original supported-input fixed-name conditions. -/
def contextFixedNamesEquiv (v : P.shape.Vertex) :
    FixedNames Cspec P.shape rfl v ≃ FixedNames P P.shape rfl v := Equiv.refl _

/-- Parameter labels retain their original name, vertex, and selected-sort
witness; no parameter value or state map is chosen by this equivalence. -/
def contextParameterNamesEquiv (v : P.shape.Vertex) :
    ParameterNames Cspec P.shape rfl v ≃
      {p : ParameterNames P P.shape rfl v //
        Declaration.sort (P.parameterSort p.val) ∈ (U (P.parameterVertex p.val)).declarations} where
  toFun p := ⟨⟨p.val.val, p.property⟩, p.val.property⟩
  invFun p := ⟨⟨p.val.val, p.property⟩, p.val.property⟩
  left_inv p := by rcases p with ⟨⟨p,hp⟩,atVertex⟩; rfl
  right_inv p := by rcases p with ⟨⟨p,atVertex⟩,hp⟩; rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k]

/-- Retention of an original shared-source occurrence is tested at its
original source declaration, before any target name map is constructed. -/
def sharedSourceNamesKept (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q) (v : Q.Vertex) :
    Set (SharedSourceNames P Q same v) := by
  cases same
  exact {p | Declaration.sort p.2.val ∈ (U p.1.val.1).declarations}

/-- A shared-target occurrence retains that same original source sort,
which is what the supported finite input uses to retain the occurrence. -/
def sharedTargetNamesKept (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q) (v : Q.Vertex) :
    Set (SharedTargetNames P Q same v) := by
  cases same
  exact {p | Declaration.sort p.2.val ∈ (U p.1.val.1).declarations}

/-- Retained parameter names are tested on their original sort and vertex;
values do not occur in this original declaration condition. -/
def parameterNamesKept (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q) (v : Q.Vertex) :
    Set (ParameterNames P Q same v) := by
  cases same
  exact {p | Declaration.sort (P.parameterSort p.val) ∈
    (U (P.parameterVertex p.val)).declarations}

/-- Read one original theory after a single common-shape transport. The
shape equality is eliminated before two independent Pi records are compared. -/
theorem originalTheoryAtShape_eq (P : PolynomialDiagramSpec k)
    (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex) :
    (theoryAtShape P S same v).obj =
      P.theory (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v) := by
  cases same
  rfl

/-- Transport a whole original interpretation only along the specified
common-shape equalities. Every original replacement and tree remains data. -/
def interpretationAtShape (P Q : PolynomialDiagramSpec k)
    (S : FiniteDiagramPresentation.{u}) (p : P.shape = S) (q : Q.shape = S)
    (a b : S.Vertex)
    (I : Interpretation
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex p.symm) a))
      (Q.theory (cast (congrArg FiniteDiagramPresentation.Vertex q.symm) b))) :
    Interpretation (theoryAtShape P S p a).obj (theoryAtShape Q S q b).obj :=
  cast (congrArg₂ (fun A B : Theory.{u} => Interpretation A B)
    (originalTheoryAtShape_eq P S p a).symm
    (originalTheoryAtShape_eq Q S q b).symm) I

/-- The common-shape edge is the same original whole finite generator. -/
def originalEdgeFromShape (P : PolynomialDiagramSpec k)
    (Q : FiniteDiagramPresentation.{u}) (same : P.shape = Q) (e : Q.Edge) : P.shape.Edge := by
  cases same
  exact e

variable {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))

/-- Original chosen representatives and original support data for the same
index/path diagram. All fields refer to original representatives, actual
derivation leaves, original quotient maps, or original retained names.
No restricted equivalence, completed native comparison, or state action is input. -/
structure IndexedContextInput where
  representatives : IndexedVertexRepresentatives
    (indexedPathSpecs P Q) (indexedPathVertex P Q same)
  supported : representatives.chosen.Closed (indexedPathContexts P Q same U)
  index_base {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    ObjectProperty.homMk (Theory.ofInterpretation
      (interpretationAtShape (P i) (P j) Q (same i) (same j) v v
        (representatives.representative
          (⟨φ, 𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)))) = T.theory.map φ v
  edge_tree (i : I) (e : Q.Edge) :
    HEq (representatives.representative
      (⟨𝟙 i, e.2.2.toPath⟩ :
        (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩))
      ((P i).interpretation (originalEdgeFromShape (P i) Q (same i) e))
  sharedSource_names {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
      (p : SharedSourceNames (P i) Q (same i) v) :
    p ∈ sharedSourceNamesKept (P i) (U i) Q (same i) v →
      T.sharedSource.map φ v p ∈ sharedSourceNamesKept (P j) (U j) Q (same j) v
  sharedTarget_names {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
      (p : SharedTargetNames (P i) Q (same i) v) :
    p ∈ sharedTargetNamesKept (P i) (U i) Q (same i) v →
      T.sharedTarget.map φ v p ∈ sharedTargetNamesKept (P j) (U j) Q (same j) v
  parameter_names {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
      (p : ParameterNames (P i) Q (same i) v) :
    p ∈ parameterNamesKept (P i) (U i) Q (same i) v →
      T.parameter.map φ v p ∈ parameterNamesKept (P j) (U j) Q (same j) v

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (I : Type u) [Groupoid.{u} I]

/-- A constant original theory diagram keeps every original finite generator. -/
def constantOriginalTheoryIndex :
    OriginalTheoryIndex (fun _ : I => P) P.shape (fun _ => rfl) where
  map _ _ := 𝟙 _
  map_id _ _ := rfl
  map_comp _ _ _ := (Category.id_comp _).symm
  square _ _ := by rw [Category.id_comp, Category.comp_id]

/-- Constant original names keep every declaration and its original sort. -/
def constantOriginalNameIndex (Name : P.shape.Vertex → Type u)
    (position : (v : P.shape.Vertex) → Name v → (P.theory v).signature.SortType) :
    OriginalNameIndex (fun _ : I => P) P.shape (fun _ => rfl)
      (constantOriginalTheoryIndex P I) (fun _ => Name) (fun _ => position) where
  map _ _ p := p
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  sort_map _ _ _ := rfl

/-- The original finite diagram supplies its constant-index input without
requiring a completed native action or any generated-object premise. -/
def constantOriginalDiagramIndex :
    OriginalDiagramIndex (fun _ : I => P) P.shape (fun _ => rfl) where
  theory := constantOriginalTheoryIndex P I
  rank_map _ _ _ := rfl
  sharedSource := constantOriginalNameIndex P I
    (fun v => SharedSourceNames P P.shape rfl v) (fun v => sharedSourceSort P P.shape rfl v)
  sharedTarget := constantOriginalNameIndex P I
    (fun v => SharedTargetNames P P.shape rfl v) (fun v => sharedTargetSort P P.shape rfl v)
  fixed := constantOriginalNameIndex P I
    (fun v => FixedNames P P.shape rfl v) (fun v => fixedSort P P.shape rfl v)
  parameter := constantOriginalNameIndex P I
    (fun v => ParameterNames P P.shape rfl v) (fun v => parameterSort P P.shape rfl v)

variable (trees : DiagramPathTrees P)

/-- Reuse the original stored path representatives and the same authored
unit/composition trees at every constant index. No tree is chosen again. -/
def constantContextRepresentatives :
    IndexedVertexRepresentatives (indexedPathSpecs (fun _ : I => P) P.shape)
      (indexedPathVertex (fun _ : I => P) P.shape (fun _ => rfl)) where
  representative f := storedPathInterpretation P f.2
  unit x := trees.unit x.2
  composition f g := trees.composition f.2 g.2

variable (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- Every original support in the product is one of the same accepted
path-tree supports. Original named-path support stays in closed itself. -/
def constantContextRepresentatives_closed :
    (constantContextRepresentatives P I trees).chosen.Closed
      (indexedPathContexts (fun _ : I => P) P.shape (fun _ => rfl) (fun _ => U)) where
  representative f := closed.representative f.2
  unit x := closed.unit x.2
  composition f g := closed.composition f.2 g.2
  identificationLeft x := nomatch x
  identificationRight x := nomatch x
  identification x := nomatch x

/-- The entire raw original context input is discharged from the original
finite diagram's authored trees and their existing original closure proof. -/
def constantIndexedContextInput :
    IndexedContextInput (fun _ : I => P) P.shape (fun _ => rfl)
      (constantOriginalDiagramIndex P I) (fun _ => U) where
  representatives := constantContextRepresentatives P I trees
  supported := constantContextRepresentatives_closed P I trees U closed
  index_base _ v := by
    apply ObjectProperty.hom_ext
    change Theory.ofInterpretation (Interpretation.identity (P.theory v)) = 𝟙 (P.theory v)
    exact Theory.ofInterpretation_id (P.theory v)
  edge_tree _ _ := HEq.rfl
  sharedSource_names _ _ _ kept := kept
  sharedTarget_names _ _ _ kept := kept
  parameter_names _ _ _ kept := kept

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedEndpointMatrices

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation Q b))
  (I : Interpretation (P.theory a) (Q.theory b))
  (support : RepresentativeSupported (crossDiagramInterpretation I) U V)
  (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
  (H : NaturalLinearPrimitiveChange I (D.models a) (E.models b))
  (same : (Q.rank b ∘ I.onSort) = P.rank a)
  (G : PolynomialBasisFamily R (P.rank a))
  (values : ∀ (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.signature a).SortType) (x : Fin (P.rank a s) → K) (j : Fin (P.rank a s)),
    G.natural.app K s x j = H.val.app K s x (Fin.cast (congrFun same s).symm j))

/-- Selected equation models retain the original empty relation vocabulary. -/
local instance contextEquationRelationEmpty {S : PolynomialDiagramSpec k}
    {v : S.shape.Vertex} (W : DeclarationContext (diagramPresentation S v)) :
    IsEmpty (equationTheory (selectedEquation W)).signature.Rel :=
  inferInstanceAs (IsEmpty (Selected.signature W).Rel)

/-- Selected equation models retain the original empty partial vocabulary. -/
local instance contextEquationPartialEmpty {S : PolynomialDiagramSpec k}
    {v : S.shape.Vertex} (W : DeclarationContext (diagramPresentation S v)) :
    IsEmpty (equationTheory (selectedEquation W)).signature.Partial :=
  inferInstanceAs (IsEmpty (Selected.signature W).Partial)

/-- Fix the actual native-model category of each literal selected equation
theory before comparing it with the category stored in the polynomial row. -/
local instance contextEquationModelCategory {S : PolynomialDiagramSpec k}
    {v : S.shape.Vertex} (W : DeclarationContext (diagramPresentation S v)) :
    Category.{u+1,u+1} (NaturalModels R (equationTheory (selectedEquation W))) :=
  @NaturalModels.instCategory.{u} R inferInstance (equationTheory (selectedEquation W))
    (contextEquationRelationEmpty W) (contextEquationPartialEmpty W)

/-- The original full GL is restricted only by the selected original sorts.
Every matrix entry and its inverse remain the same original GL data. -/
def crossContextBasis : PolynomialBasisFamily R (P.rank a ∘ Subtype.val :
    (Selected.signature U).SortType → ℕ) := fun s => G s.val

/-- The target state rank is the same originally prescribed equality at
retained source sorts, independent of module or matrix invertibility. -/
def crossContextRankEquality :
    ((interpretationPullbackFunctor (crossSelectedEquationInterpretation U V
      support.restrictedInterpretation)).obj (contextSelectedTotalModel E V).fiber).1 =
        (contextSelectedTotalModel D U).fiber.1 := by
  funext s
  exact congrFun same s.val

/-- Actual original primitive preservation and the full original GL construct
the entire selected native state Iso, including its inverse family. -/
def crossContextStateIso :
    (contextSelectedTotalModel D U).fiber ≅
      (interpretationPullbackFunctor (crossSelectedEquationInterpretation U V
        support.restrictedInterpretation)).obj (contextSelectedTotalModel E V).fiber :=
  isoOfRankHom
    (selectedEquationModel U (ambientModelSelect (diagramAmbientModel D a) U))
    ((interpretationPullbackFunctor (crossSelectedEquationInterpretation U V
      support.restrictedInterpretation)).obj (contextSelectedTotalModel E V).fiber)
    (crossContextRankEquality (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (same := same))
    (naturalChangeHomEquiv _ _ _ (crossDiagramContextChange U V I support D E H))
    (crossContextBasis U G)
    (fun K _ _ s x j => values K s.val x j)

/-- The state Iso has the same actual full context Hom constructed from the
original native H, rather than a separately selected target Hom. -/
theorem crossContextStateIso_hom :
    (crossContextStateIso (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values)).hom =
      naturalChangeHomEquiv _ _ _ (crossDiagramContextChange U V I support D E H) :=
  isoOfRankHom_hom
    (selectedEquationModel U (ambientModelSelect (diagramAmbientModel D a) U))
    ((interpretationPullbackFunctor (crossSelectedEquationInterpretation U V
      support.restrictedInterpretation)).obj (contextSelectedTotalModel E V).fiber)
    (crossContextRankEquality (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (same := same))
    (naturalChangeHomEquiv _ _ _ (crossDiagramContextChange U V I support D E H))
    (crossContextBasis U G)
    (fun K _ _ s x j => values K s.val x j)

/-- At the specified original restricted index Iso, original H and original
full GL derive the whole selected endpoint Iso. The index Iso is metadata
from the original supported theory functor, not a completed state action. -/
def crossContextEndpoint
    (α : (contextSelectedTotalModel D U).base ≅ (contextSelectedTotalModel E V).base)
    (base : α.hom = ObjectProperty.homMk (Theory.ofInterpretation
      (crossSelectedEquationInterpretation U V support.restrictedInterpretation))) :
    TotalEndpointIso (polynomialTotalSemantics R)
      (contextSelectedTotalModel D U) (contextSelectedTotalModel E V) where
  theoryIso := α
  stateIso := crossContextStateIso (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values) ≪≫
    eqToIso (congrArg (fun f : (contextSelectedTotalModel D U).base ⟶
      (contextSelectedTotalModel E V).base =>
      ((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj
        (contextSelectedTotalModel E V).fiber) base).symm

/-- Whole total-arrow assembly transports only its target fiber along the
specified base equality. This is checked before concrete models are supplied. -/
private theorem endpointStateTransport_toHom {J : Type u} [Category J]
    (F : TheorySemantics J) {X Y : TotalCategory F} (α : X.base ≅ Y.base)
    (g : X.base ⟶ Y.base) (base : α.hom = g)
    (e : X.fiber ≅ (F.map g.op.toLoc).toFunctor.obj Y.fiber) :
    (⟨α, e ≪≫ eqToIso (congrArg (fun f : X.base ⟶ Y.base =>
      (F.map f.op.toLoc).toFunctor.obj Y.fiber) base).symm⟩ : TotalEndpointIso F X Y).toHom =
        (⟨g,e.hom⟩ : X ⟶ Y) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ base
  rfl

/-- The constructed full selected endpoint retains the very same actual
selected H in the original total category, including its original base. -/
theorem crossContextEndpoint_toHom
    (α : (contextSelectedTotalModel D U).base ≅ (contextSelectedTotalModel E V).base)
    (base : α.hom = ObjectProperty.homMk (Theory.ofInterpretation
      (crossSelectedEquationInterpretation U V support.restrictedInterpretation))) :
    (crossContextEndpoint (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values) α base).toHom =
      crossDiagramContextTotalHom U V I support D E H := by
  exact (endpointStateTransport_toHom (polynomialTotalSemantics R) α _ base
    (crossContextStateIso (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values))).trans
      (congrArg (fun h : (contextSelectedTotalModel D U).fiber ⟶
        (interpretationPullbackFunctor (crossSelectedEquationInterpretation U V
          support.restrictedInterpretation)).obj (contextSelectedTotalModel E V).fiber =>
          (⟨ObjectProperty.homMk (Theory.ofInterpretation
            (crossSelectedEquationInterpretation U V support.restrictedInterpretation)),h⟩ :
              contextSelectedTotalModel D U ⟶ contextSelectedTotalModel E V))
        (crossContextStateIso_hom (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values)))

/-- The original full endpoint square on every algebra is unchanged after
forgetting only retained-name witnesses. This supplies the actual native
point readout used to prove all simultaneous context comparison squares. -/
theorem crossContextEndpoint_points
    (α : (contextSelectedTotalModel D U).base ≅ (contextSelectedTotalModel E V).base)
    (base : α.hom = ObjectProperty.homMk (Theory.ofInterpretation
      (crossSelectedEquationInterpretation U V support.restrictedInterpretation)))
    (K : Type u) [CommRing K] [Algebra R K]
    (p : PolynomialIndexedPoints.Points K (contextSelectedTotalModel D U)) :
    contextPointsForget E V K
        (PolynomialIndexedPoints.map K
          (crossContextEndpoint (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values) α base).toHom p) =
      PolynomialIndexedPoints.map K (X := diagramTotalModel D a) (Y := diagramTotalModel E b)
        ⟨ObjectProperty.homMk (Theory.ofInterpretation I), naturalChangeHomEquiv I _ _ H⟩
        (contextPointsForget D U K p) :=
  (congrArg (fun h : contextSelectedTotalModel D U ⟶ contextSelectedTotalModel E V =>
    contextPointsForget E V K (PolynomialIndexedPoints.map K h p))
      (crossContextEndpoint_toHom (U := U) (V := V) (I := I) (support := support) (D := D) (E := E) (H := H) (same := same) (G := G) (values := values) α base)).trans
        (crossDiagramContextTotalHom_points U V I support D E H K p)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates


variable {k : Type u} [CommRing k] {I : Type u}
  (P Q : I → PolynomialDiagramSpec k)
  (R : Type u) [CommRing R] [Algebra k R]

/-- The original unary tagging rule keeps its one original placeholder;
only its proved output-type equality is transported. -/
def indexedDiagramRootTree (i : I) (t : DiagramRuleType (Q i))
    (root : t = none) (p : (indexedDiagramRules Q R).Parameter (Sum.inr i)) :
    OpenRuleExpr (indexedDiagramRules Q R)
      (fun _ : Fin 1 => some ⟨i, t⟩) none := by
  cases root
  exact OpenRuleExpr.app (R := indexedDiagramRules Q R) (Sum.inr i) p
    (fun j => OpenRuleExpr.var j)

/-- The unary root reads the same single supplied value after the original
output-type transport, with no candidate quote or replacement input. -/
theorem indexedDiagramRootTree_evaluates (i : I) (t : DiagramRuleType (Q i))
    (root : t = none) (p : (indexedDiagramRules Q R).Parameter (Sum.inr i))
    (values : (j : Fin 1) → (wholeDiagramRules (Q i) R).Data t) :
    OpenRuleEvaluates (R := indexedDiagramRules Q R)
      (Γ := fun _ : Fin 1 => some ⟨i, t⟩) values
      (indexedDiagramRootTree Q R i t root p)
      (⟨i, cast (congrArg (wholeDiagramRules (Q i) R).Data root)
        (values ⟨0, by decide⟩)⟩ : IndexedDiagramCandidate Q R) := by
  cases root
  exact OpenRuleEvaluates.app (R := indexedDiagramRules Q R) (Sum.inr i) p
    (fun j => OpenRuleExpr.var j) values (fun j => OpenRuleEvaluates.var j)
    (Set.mem_univ _)

variable
  (F : (i : I) → RuleExpressionSubstitution (wholeDiagramRules (P i) R)
    (wholeDiagramRules (Q i) R))
  (rootEq : ∀ i, (F i).onType none = none)

/-- Each fiber's original replacement tree is embedded into the target indexed
arithmetic; the unary root keeps its original unique input position. -/
def indexedDiagramSubstitutionLift :
    RuleExpressionSubstitution (indexedDiagramRules P R) (indexedDiagramRules Q R) where
  onType
    | some ⟨i, t⟩ => some ⟨i, (F i).onType t⟩
    | none => none
  rule
    | .inl ⟨i, r⟩, p =>
        ((F i).rule r p).translate (indexedDiagramSubstitution Q R i)
    | .inr i, p =>
        indexedDiagramRootTree Q R i ((F i).onType none) (rootEq i) p

/-- Every old arithmetic rule is the actual old open tree translated into the
indexed target; no evaluation quote is used in this syntactic readout. -/
theorem indexedDiagramSubstitutionLift_fiber_rule (i : I)
    (r : DiagramRule (P i)) (p : (wholeDiagramRules (P i) R).Parameter r) :
    (indexedDiagramSubstitutionLift P Q R F rootEq).rule (.inl ⟨i, r⟩) p =
      ((F i).rule r p).translate (indexedDiagramSubstitution Q R i) := rfl

/-- The common-output rule is the original unary root with the same one
placeholder and the supplied equality of its original output type. -/
theorem indexedDiagramSubstitutionLift_root_rule (i : I)
    (p : (indexedDiagramRules P R).Parameter (Sum.inr i)) :
    (indexedDiagramSubstitutionLift P Q R F rootEq).rule (Sum.inr i) p =
      indexedDiagramRootTree Q R i ((F i).onType none) (rootEq i) p := rfl

variable
  (onData : (i : I) → (t : DiagramRuleType (P i)) →
    (wholeDiagramRules (P i) R).Data t → (wholeDiagramRules (Q i) R).Data ((F i).onType t))

/-- The indexed value action preserves each translation index and applies only
its original fiber action; output equality transports the same whole value. -/
def indexedDiagramSubstitutionLiftData : (t : IndexedDiagramRuleType P) →
    (indexedDiagramRules P R).Data t → (indexedDiagramRules Q R).Data
      ((indexedDiagramSubstitutionLift P Q R F rootEq).onType t)
  | some ⟨i, t⟩, x => onData i t x
  | none, c => ⟨c.1, cast (congrArg (wholeDiagramRules (Q c.1) R).Data (rootEq c.1))
      (onData c.1 none c.2)⟩

/-- Primitive soundness is generated from each original fiber's domain checks
and actual replacement-tree evaluation, including the single root input. -/
theorem indexedDiagramSubstitutionLift_sound
    (sound : ∀ i, RuleExpressionSubstitutionSound (F i) (onData i)) :
    RuleExpressionSubstitutionSound (indexedDiagramSubstitutionLift P Q R F rootEq)
      (indexedDiagramSubstitutionLiftData P Q R F rootEq onData) := by
  intro r p values defined
  cases r with
  | inl r =>
      rcases r with ⟨i, r⟩
      exact (sound i r p values defined).translate (indexedDiagramSubstitution Q R i)
        (fun _ x => x) (indexedDiagramSubstitution_sound Q R i)
  | inr i =>
      exact indexedDiagramRootTree_evaluates Q R i ((F i).onType none) (rootEq i) p
        (fun j => onData i none (values j))

/-- Every defined original indexed tree is mapped by this actual substitution;
its output is the original fiber value action, never a fresh quoted tree. -/
theorem indexedDiagramSubstitutionLift_candidate
    (sound : ∀ i, RuleExpressionSubstitutionSound (F i) (onData i))
    {t : IndexedDiagramRuleType P} (e : RuleCandidate (indexedDiagramRules P R) t) :
    ((indexedDiagramSubstitutionLift P Q R F rootEq).candidate
      (indexedDiagramSubstitutionLiftData P Q R F rootEq onData)
      (indexedDiagramSubstitutionLift_sound P Q R F rootEq onData sound) e).eval =
        indexedDiagramSubstitutionLiftData P Q R F rootEq onData t e.eval :=
  (indexedDiagramSubstitutionLift P Q R F rootEq).eval_candidate
    (indexedDiagramSubstitutionLiftData P Q R F rootEq onData)
    (indexedDiagramSubstitutionLift_sound P Q R F rootEq onData sound) e

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates


variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} (P : I → PolynomialDiagramSpec k)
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

/-- The actual original supported-context restriction is performed separately
at every translation index with all its authored path trees and conditions. -/
def indexedDiagramContextSpecs (i : I) : PolynomialDiagramSpec k :=
  supportedDiagramSpec (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- Actual Ctx transport substitutes each original heterogeneous open tree
and preserves the original indexed unary root's one placeholder. -/
def indexedDiagramContextSubstitution :
    RuleExpressionSubstitution (indexedDiagramRules P R) (indexedDiagramRules Qctx R) :=
  indexedDiagramSubstitutionLift P Qctx R
    (fun i => diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun _ => rfl)

/-- The value action is the actual original supported Ctx action at every
fiber and all intermediate arithmetic types, retaining the translation index. -/
def indexedDiagramContextRuleData : (t : IndexedDiagramRuleType P) →
    (indexedDiagramRules P R).Data t → (indexedDiagramRules Qctx R).Data
      ((indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport).onType t) :=
  indexedDiagramSubstitutionLiftData P Qctx R
    (fun i => diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun _ => rfl)
    (fun i => diagramContextRuleData (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))

/-- The original Ctx primitive soundness is discharged for every fiber;
there is no completed-target, whole-Hom or evaluation-equivalence premise. -/
theorem indexedDiagramContextSubstitution_sound :
    RuleExpressionSubstitutionSound
      (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport)
      (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport) :=
  indexedDiagramSubstitutionLift_sound P Qctx R
    (fun i => diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun _ => rfl)
    (fun i => diagramContextRuleData (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))
    (fun i => diagramContextSubstitution_sound (R := R) (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i))

/-- Each actual arithmetic fiber rule is its original Ctx open tree embedded
node-for-node into the target indexed grammar, without quoting its output. -/
theorem indexedDiagramContextSubstitution_fiber_rule (i : I) (r : DiagramRule (P i))
    (p : (wholeDiagramRules (P i) R).Parameter r) :
    (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport).rule (.inl ⟨i, r⟩) p =
      ((diagramContextSubstitution (R := R) (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)).rule r p).translate
          (indexedDiagramSubstitution Qctx R i) := rfl

/-- The actual Ctx unary root retains its single original typed placeholder
and original root parameter; only the original fiber subtree is substituted. -/
theorem indexedDiagramContextSubstitution_root_rule (i : I)
    (p : (indexedDiagramRules P R).Parameter (Sum.inr i)) :
    (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport).rule (Sum.inr i) p =
      OpenRuleExpr.app (R := indexedDiagramRules Qctx R) (Sum.inr i) p
        (fun j => OpenRuleExpr.var j) := rfl

/-- Evaluation of every original defined indexed arithmetic tree is preserved
by the actual Ctx substitution and its discharged original primitive soundness. -/
theorem indexedDiagramContextSubstitution_evaluates
    {t : IndexedDiagramRuleType P}
    {e : RuleExpr (indexedDiagramRules P R) t} {x : (indexedDiagramRules P R).Data t}
    (evaluated : RuleEvaluates e x) :
    RuleEvaluates
      ((indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport).expression e)
      (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport t x) :=
  (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport).expression_evaluates
    (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport)
    (indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport) evaluated

/-- The common output remains exactly the common output type under Ctx. -/
theorem indexedDiagramContextSubstitution_output :
    (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport).onType none = none := rfl

/-- A substituted original indexed candidate keeps its original index and
has precisely the actual original Ctx value, including full coefficients,
parameters and inverse-unit entries from the original native input. -/
theorem indexedDiagramContextSubstitution_candidate
    (e : RuleCandidate (indexedDiagramRules P R) none) :
    ((indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport).candidate
      (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport)
      (indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport) e).eval =
      (⟨e.eval.1,
        diagramContextCandidate (R := R) (P e.eval.1) (U e.eval.1) (trees e.eval.1) (closed e.eval.1)
          (fixedSorts e.eval.1) (fixedTotals e.eval.1) (fixedQuantities e.eval.1)
          (extraSupport e.eval.1) (unitSupport e.eval.1) e.eval.2.toSemantic⟩ :
        IndexedDiagramCandidate Qctx R) :=
  (indexedDiagramContextSubstitution (R := R) P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport).eval_candidate
    (indexedDiagramContextRuleData (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport)
    (indexedDiagramContextSubstitution_sound (R := R) P U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport) e

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {a : P.shape.Vertex} {b : Q.shape.Vertex}

/-- At the specified original representative, extracting a primitive change
keeps every original state coordinate, with its prescribed rank transport. -/
theorem crossDiagramOriginalHomEquiv_rank_coordinate
    (I : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (h : {h : diagramTotalModel D a ⟶ diagramTotalModel E b //
      h.base = ObjectProperty.homMk (Theory.ofInterpretation I)})
    (endpointSame : (((polynomialTotalSemantics R).map h.val.base.op.toLoc).toFunctor.obj
      (diagramTotalModel E b).fiber).1 = (diagramTotalModel D a).fiber.1)
    (originalSame : Q.rank b ∘ I.onSort = P.rank a)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.theory a).signature.SortType) (x : Fin (P.rank a s) → K)
    (j : Fin (P.rank a s)) :
    h.val.fiber.val.app K s x (Fin.cast (congrFun endpointSame.symm s) j) =
      (crossDiagramOriginalHomEquiv I D E h).val.app K s x
        (Fin.cast (congrFun originalSame.symm s) j) := by
  rcases h with ⟨⟨base, state⟩, baseEq⟩
  cases baseEq
  rfl

/-- The full GL extracted from an arbitrary original whole Iso acts by the
very same original cross-diagram primitive Hom on every algebra and coordinate.
The authored representative, its base equality and both original rank proofs
are retained; no native-image condition is assumed. -/
theorem crossDiagramOriginalHomEquiv_endpoint_matrices
    (I : Interpretation (P.theory a) (Q.theory b))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (e : diagramTotalModel D a ≅ diagramTotalModel E b)
    (baseEq : e.hom.base = ObjectProperty.homMk (Theory.ofInterpretation I))
    (endpointSame : (((polynomialTotalSemantics R).map e.hom.base.op.toLoc).toFunctor.obj
      (diagramTotalModel E b).fiber).1 = (diagramTotalModel D a).fiber.1)
    (originalSame : Q.rank b ∘ I.onSort = P.rank a)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.theory a).signature.SortType) (x : Fin (P.rank a s) → K)
    (j : Fin (P.rank a s)) :
    (polynomialEndpointMatrices (TotalEndpointIso.ofIso e) endpointSame).natural.app K s x j =
      (crossDiagramOriginalHomEquiv I D E ⟨e.hom, baseEq⟩).val.app K s x
        (Fin.cast (congrFun originalSame.symm s) j) := by
  have point := isoAtRankMatrices_hom endpointSame
    (TotalEndpointIso.ofIso e).stateIso K s x j
  rw [TotalEndpointIso.ofIso_stateIso_hom] at point
  exact point.trans (crossDiagramOriginalHomEquiv_rank_coordinate
    I D E ⟨e.hom, baseEq⟩ endpointSame originalSame K s x j)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedNativeComparisons PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (C : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (C i).shape = Q) (F : TheoryIndex (I := I) Q)
  (objects : ∀ (i : I) (v : Q.Vertex), (F.theory v).obj i = theoryAtShape (C i) Q (same i) v)

/-- Present the derived supported theory functor at the literal original
selected finite-specification objects. Only object equality is transported. -/
def contextTheoryOnSpecs (v : Q.Vertex) : I ⥤ PolynomialTheory.{u} where
  obj i := theoryAtShape (C i) Q (same i) v
  map {i j} φ := eqToHom (objects i v).symm ≫ (F.theory v).map φ ≫ eqToHom (objects j v)
  map_id i := by
    rw [(F.theory v).map_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp φ ψ := by
    rw [(F.theory v).map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The original supported theory action and its literal-specification
presentation are naturally isomorphic by those same object equalities. -/
def contextTheoryOnSpecsIso (v : Q.Vertex) : F.theory v ≅ contextTheoryOnSpecs C Q same F objects v :=
  NatIso.ofComponents (fun i => eqToIso (objects i v)) (fun {i j} φ => by
    change (F.theory v).map φ ≫ eqToHom (objects j v) =
      eqToHom (objects i v) ≫ eqToHom (objects i v).symm ≫
        (F.theory v).map φ ≫ eqToHom (objects j v)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

/-- The same original supported generator is reused at its two literal
selected objects. Naturality retains the complete original mixed theory square. -/
def contextTheoryEdgeOnSpecs (e : Q.Edge) :
    contextTheoryOnSpecs C Q same F objects e.1 ⟶
      contextTheoryOnSpecs C Q same F objects e.2.1 :=
  (contextTheoryOnSpecsIso C Q same F objects e.1).inv ≫ F.edgeTheory e ≫
    (contextTheoryOnSpecsIso C Q same F objects e.2.1).hom

variable (edges : ∀ (i : I) (e : Q.Edge),
  theoryEdgeAtShape (C i) Q (same i) e = (contextTheoryEdgeOnSpecs C Q same F objects e).app i)

/-- The actual selected finite inputs receive their original theory index.
Its generator agreement is discharged from the original stored edge trees
when this construction is applied, before native context maps are assembled. -/
def contextOriginalTheoryIndexOf : OriginalTheoryIndex C Q same where
  map φ v := (contextTheoryOnSpecs C Q same F objects v).map φ
  map_id i v := (contextTheoryOnSpecs C Q same F objects v).map_id i
  map_comp φ ψ v := (contextTheoryOnSpecs C Q same F objects v).map_comp φ ψ
  square {i j} φ e := by
    rw [edges i e, edges j e]
    exact (contextTheoryEdgeOnSpecs C Q same F objects e).naturality φ

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {a : P.shape.Vertex}

/-- The actual literal selected-equation theory, independently of a model. -/
def contextSelectedPolynomialTheory (U : DeclarationContext (diagramPresentation P a)) :
    PolynomialTheory.{u} := ⟨equationTheory (selectedEquation U), inferInstance, inferInstance⟩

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

/-- The common-shape theory of the actual supported input is the same
original selected equation theory, with no additional theory action. -/
theorem supportedTheoryAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) :
    theoryAtShape Cspec S same v = contextSelectedPolynomialTheory
      (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) v)) := by
  cases same
  rfl

/-- A whole original generator equality transports the same restricted
program and proof trees; selection proofs are propositions only. -/
theorem supportedTheoryEdgeAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (e : S.Edge)
    (J : Interpretation
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.1))
      (P.theory (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.2.1)))
    (tree : HEq J (P.interpretation (originalEdgeFromShape P S same e)))
    (support : RepresentativeSupported (crossDiagramInterpretation J)
      (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.1))
      (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.2.1))) :
    theoryEdgeAtShape Cspec S same e =
      eqToHom (supportedTheoryAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same e.1) ≫
      ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.1))
        (U (cast (congrArg FiniteDiagramPresentation.Vertex same.symm) e.2.1))
          support.restrictedInterpretation)) ≫
      eqToHom (supportedTheoryAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same e.2.1).symm := by
  cases same
  have raw : J = P.interpretation e := eq_of_heq tree
  subst J
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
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

/-- The raw original representatives and supports determine the actual
restricted theory graph on the original index and finite shape. -/
def indexedContextTheoryData (A : IndexedContextInput P Q same T U) : TheoryIndex (I := I) Q :=
  indexedOriginalContextTheoryIndex P Q same A.representatives U A.supported

/-- The original chosen-context objects are the literal equation theories
of the same actual supported finite input at every original index. -/
theorem indexedContextTheoryObjects (A : IndexedContextInput P Q same T U) (i : I) (v : Q.Vertex) :
    ((indexedContextTheoryData P Q same T U A).theory v).obj i =
      theoryAtShape (Cctx i) Q (same i) v :=
  (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
    Q (same i) v).symm

/-- Every literal selected generator agrees with the restricted original
product generator because its original stored representative is the same
whole Pi interpretation, including its authored derivation nodes. -/
theorem indexedContextTheoryEdges (A : IndexedContextInput P Q same T U) (i : I) (e : Q.Edge) :
    theoryEdgeAtShape (Cctx i) Q (same i) e =
      (contextTheoryEdgeOnSpecs Cctx Q same (indexedContextTheoryData P Q same T U A)
        (indexedContextTheoryObjects P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport A) e).app i := by
  change theoryEdgeAtShape (Cctx i) Q (same i) e =
    eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      Q (same i) e.1) ≫
    ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
      (U i (originalVertexFromShape P Q same i e.1))
      (U i (originalVertexFromShape P Q same i e.2.1))
      (A.supported.representative
        (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩)).restrictedInterpretation)) ≫
    eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
      (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
      Q (same i) e.2.1).symm
  exact supportedTheoryEdgeAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
    Q (same i) e
    (A.representatives.representative
      (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩))
    (A.edge_tree i e) (A.supported.representative
      (⟨𝟙 i,e.2.2.toPath⟩ : (⟨i,e.1⟩ : I × Paths Q.Vertex) ⟶ ⟨i,e.2.1⟩))

/-- Original raw representatives and their original supports construct the
entire theory index of the actual supported finite specifications. The input
contains neither this target functor nor a target equivalence certificate. -/
def indexedContextOriginalTheoryIndex (A : IndexedContextInput P Q same T U) :
    OriginalTheoryIndex Cctx Q same :=
  contextOriginalTheoryIndexOf Cctx Q same (indexedContextTheoryData P Q same T U A)
    (indexedContextTheoryObjects P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A)
    (indexedContextTheoryEdges P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport A)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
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

/-- Forget only original retained-sort witnesses in the same common shape. -/
def contextSortForget (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex) :
    (theoryAtShape Cspec S same v).obj.signature.SortType →
      (theoryAtShape P S same v).obj.signature.SortType := by
  cases same
  exact Subtype.val

/-- An actual original retained sort is determined by its original name. -/
theorem contextSortForget_injective (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) :
    Function.Injective (contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport S same v) := by
  cases same
  exact Subtype.val_injective

/-- Every selected rank is that same original prescribed rank at the original
sort. This holds at zero rank and does not use module invertibility. -/
theorem contextRankAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S) (v : S.Vertex) :
    rankAtShape Cspec S same v = rankAtShape P S same v ∘
      contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same v := by
  cases same
  rfl

/-- Common-shape shared-source names are exactly the retained original names. -/
def contextSharedSourceNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : SharedSourceNames Cspec S same v ≃
      {p : SharedSourceNames P S same v // p ∈ sharedSourceNamesKept P U S same v} := by
  cases same
  exact contextSharedSourceNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- Common-shape shared-target names retain their original source declarations. -/
def contextSharedTargetNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : SharedTargetNames Cspec S same v ≃
      {p : SharedTargetNames P S same v // p ∈ sharedTargetNamesKept P U S same v} := by
  cases same
  exact contextSharedTargetNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- Every original fixed-name occurrence is retained at the same common vertex. -/
def contextFixedNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : FixedNames Cspec S same v ≃ FixedNames P S same v := by
  cases same
  exact contextFixedNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- Common-shape parameter names retain exactly their original declaration test. -/
def contextParameterNamesAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) : ParameterNames Cspec S same v ≃
      {p : ParameterNames P S same v // p ∈ parameterNamesKept P U S same v} := by
  cases same
  exact contextParameterNamesEquiv P U trees closed fixedSorts fixedTotals fixedQuantities
    extraSupport unitSupport v

/-- The actual retained shared-source position is its same original sort. -/
theorem contextSharedSourceSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : SharedSourceNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (sharedSourceSort Cspec S same v p) =
      sharedSourceSort P S same v
        ((contextSharedSourceNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p).val := by
  cases same
  rcases p with ⟨⟨e,atVertex⟩,⟨⟨s,hs⟩,shared⟩⟩
  subst v
  rfl

/-- The target occurrence is the same original interpreted source sort;
canonical Law selection cannot introduce another target position. -/
theorem contextSharedTargetSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : SharedTargetNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (sharedTargetSort Cspec S same v p) =
      sharedTargetSort P S same v
        ((contextSharedTargetNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p).val := by
  cases same
  rcases p with ⟨⟨e,atVertex⟩,⟨⟨s,hs⟩,shared⟩⟩
  subst v
  rfl

/-- Every retained fixed-name sort reads back as the same original fixed sort. -/
theorem contextFixedSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : FixedNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (fixedSort Cspec S same v p) =
      fixedSort P S same v
        ((contextFixedNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p) := by
  cases same
  rcases p with ⟨⟨f,atVertex⟩,s⟩
  subst v
  rfl

/-- Every retained parameter position is its original parameter sort. -/
theorem contextParameterSortAtShape (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (p : ParameterNames Cspec S same v) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport S same v
      (parameterSort Cspec S same v p) =
      parameterSort P S same v
        ((contextParameterNamesAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport S same v) p).val := by
  cases same
  rcases p with ⟨⟨p,hp⟩,atVertex⟩
  subst v
  rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- Equality transport of a polynomial theory is equality transport of its
original sort names. No representative is chosen for this readout. -/
theorem polynomialSortMap_eqToHom {A B : PolynomialTheory.{u}} (same : A = B)
    (s : A.obj.signature.SortType) :
    Theory.sortMap (eqToHom same).hom s =
      cast (congrArg (fun T : PolynomialTheory.{u} => T.obj.signature.SortType) same) s := by
  cases same
  rfl

/-- Transport a whole original interpretation across two independent theory
equalities and read precisely the corresponding original sort casts. -/
theorem interpretationCast_onSort {S T S' T' : Theory.{u}}
    (source : S = S') (target : T = T') (J : Interpretation S T)
    (s : S'.signature.SortType) :
    (cast (congrArg₂ (fun A B : Theory.{u} => Interpretation A B) source target) J).onSort s =
      cast (congrArg (fun A : Theory.{u} => A.signature.SortType) target)
        (J.onSort (cast (congrArg (fun A : Theory.{u} => A.signature.SortType) source.symm) s)) := by
  cases source
  cases target
  rfl

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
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

/-- Forgetting the actual selected sort is the original retained subtype
projection, conjugated only by its two common-shape presentation equalities. -/
theorem contextSortForget_cast (S : FiniteDiagramPresentation.{u}) (same : P.shape = S)
    (v : S.Vertex) (s : (theoryAtShape Cspec S same v).obj.signature.SortType) :
    contextSortForget P U trees closed fixedSorts fixedTotals fixedQuantities
        extraSupport unitSupport S same v s =
      cast (congrArg (fun T : Theory.{u} => T.signature.SortType)
        (originalTheoryAtShape_eq P S same v).symm)
        (cast (congrArg (fun T : PolynomialTheory.{u} => T.obj.signature.SortType)
          (supportedTheoryAtShape P U trees closed fixedSorts fixedTotals fixedQuantities
            extraSupport unitSupport S same v)) s).val := by
  cases same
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

local notation "CTctx" => indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "sortForget" => fun (i : I) (v : Q.Vertex) =>
  contextSortForget (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i)
    (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v

/-- The selected index sort map is the same original α sort map on retained
sorts, with only the original common-shape equality transports inserted. -/
theorem indexedContextSortMapForget (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
    (s : (theoryAtShape (Cctx i) Q (same i) v).obj.signature.SortType) :
    sortForget j v (Theory.sortMap ((CTctx A).map φ v).hom s) =
      Theory.sortMap (T.theory.map φ v).hom (sortForget i v s) := by
  let raw := A.representatives.representative
    (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ : (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)
  have originalMap := congrArg
    (fun f : theoryAtShape (P i) Q (same i) v ⟶ theoryAtShape (P j) Q (same j) v =>
      Theory.sortMap f.hom) (A.index_base φ v)
  have selectedMap : (CTctx A).map φ v =
      eqToHom (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
        Q (same i) v) ≫
      ObjectProperty.homMk (Theory.ofInterpretation (crossSelectedEquationInterpretation
        (U i (originalVertexFromShape P Q same i v))
        (U j (originalVertexFromShape P Q same j v))
        (A.supported.representative
          (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation)) ≫
      eqToHom (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
        Q (same j) v).symm := rfl
  have sortReadout (t : Selected.SortName (U i (originalVertexFromShape P Q same i v))) :
      ((crossSelectedEquationInterpretation
        (U i (originalVertexFromShape P Q same i v))
        (U j (originalVertexFromShape P Q same j v))
        (A.supported.representative
          (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
            (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)).restrictedInterpretation).onSort t).val =
        raw.onSort t.val :=
    RepresentativeSupported.restrictedInterpretation_onSort
      (A.supported.representative
        (⟨φ,𝟙 (show Paths Q.Vertex from v)⟩ :
          (⟨i,v⟩ : I × Paths Q.Vertex) ⟶ ⟨j,v⟩)) t
  calc
    _ = (interpretationAtShape (P i) (P j) Q (same i) (same j) v v raw).onSort
        (sortForget i v s) := by
      rw [selectedMap]
      dsimp only
      rw [contextSortForget_cast (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)]
      simp only [ObjectProperty.FullSubcategory.comp_hom, Theory.sortMap_comp,
        Function.comp_apply, polynomialSortMap_eqToHom, ObjectProperty.homMk,
        Theory.sortMap_ofInterpretation]
      unfold interpretationAtShape
      rw [interpretationCast_onSort
        (originalTheoryAtShape_eq (P i) Q (same i) v).symm
        (originalTheoryAtShape_eq (P j) Q (same j) v).symm raw]
      rw [contextSortForget_cast (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)]
      simp only [cast_cast, cast_eq, sortReadout]
    _ = _ := congrFun originalMap (sortForget i v s)

/-- Prescribed ranks for the actual context index come from the original
Pi ranks and original α correspondence, not from GL invertibility. -/
theorem indexedContextRankMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
    (s : (theoryAtShape (Cctx i) Q (same i) v).obj.signature.SortType) :
    rankAtShape (Cctx j) Q (same j) v (Theory.sortMap ((CTctx A).map φ v).hom s) =
      rankAtShape (Cctx i) Q (same i) v s := by
  calc
    _ = rankAtShape (P j) Q (same j) v
        (sortForget j v (Theory.sortMap ((CTctx A).map φ v).hom s)) :=
      congrFun (contextRankAtShape (P j) (U j) (trees j) (closed j)
        (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j)
        Q (same j) v) _
    _ = rankAtShape (P j) Q (same j) v (Theory.sortMap (T.theory.map φ v).hom (sortForget i v s)) :=
      congrArg (rankAtShape (P j) Q (same j) v)
        (indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities
          extraSupport unitSupport A φ v s)
    _ = rankAtShape (P i) Q (same i) v (sortForget i v s) := T.rank_map φ v (sortForget i v s)
    _ = _ := (congrFun (contextRankAtShape (P i) (U i) (trees i) (closed i)
        (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i)
        Q (same i) v) s).symm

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

local notation "CTctx" => indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "sortForget" => fun (i : I) (v : Q.Vertex) =>
  contextSortForget (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i)
    (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v

/-- Original sharedSource names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextSharedSourceNameFunctor (A : IndexedContextInput P Q same T U) (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (retainedNameFunctor (T.sharedSource.toFunctor v)
      (fun i => sharedSourceNamesKept (P i) (U i) Q (same i) v)
      (fun φ p kept => A.sharedSource_names φ v p kept))
    (fun i => SharedSourceNames (Cctx i) Q (same i) v)
    (fun i => (contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported sharedSource name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextSharedSourceNameMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : SharedSourceNames (Cctx i) Q (same i) v) :
    ((contextSharedSourceNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val =
      T.sharedSource.map φ v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val :=
  congrArg Subtype.val ((contextSharedSourceNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _)

/-- The supported sharedSource declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextSharedSourceNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => SharedSourceNames (Cctx i) Q (same i) v)
      (fun i v => sharedSourceSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ
  map_id i v := (indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_id i
  map_comp φ ψ v := (indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (sharedSourceSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sharedSourceSort (P i) Q (same i) v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextSharedSourceSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = sharedSourceSort (P j) Q (same j) v (T.sharedSource.map φ v ((contextSharedSourceNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        T.sharedSource.sort_map φ v _
      _ = sharedSourceSort (P j) Q (same j) v
          ((contextSharedSourceNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val :=
        congrArg (sharedSourceSort (P j) Q (same j) v)
          (indexedContextSharedSourceNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p).symm
      _ = _ := (contextSharedSourceSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextSharedSourceNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).symm

/-- Original sharedTarget names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextSharedTargetNameFunctor (A : IndexedContextInput P Q same T U) (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (retainedNameFunctor (T.sharedTarget.toFunctor v)
      (fun i => sharedTargetNamesKept (P i) (U i) Q (same i) v)
      (fun φ p kept => A.sharedTarget_names φ v p kept))
    (fun i => SharedTargetNames (Cctx i) Q (same i) v)
    (fun i => (contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported sharedTarget name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextSharedTargetNameMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : SharedTargetNames (Cctx i) Q (same i) v) :
    ((contextSharedTargetNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val =
      T.sharedTarget.map φ v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val :=
  congrArg Subtype.val ((contextSharedTargetNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _)

/-- The supported sharedTarget declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextSharedTargetNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => SharedTargetNames (Cctx i) Q (same i) v)
      (fun i v => sharedTargetSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ
  map_id i v := (indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_id i
  map_comp φ ψ v := (indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (sharedTargetSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sharedTargetSort (P i) Q (same i) v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextSharedTargetSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = sharedTargetSort (P j) Q (same j) v (T.sharedTarget.map φ v ((contextSharedTargetNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        T.sharedTarget.sort_map φ v _
      _ = sharedTargetSort (P j) Q (same j) v
          ((contextSharedTargetNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val :=
        congrArg (sharedTargetSort (P j) Q (same j) v)
          (indexedContextSharedTargetNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p).symm
      _ = _ := (contextSharedTargetSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextSharedTargetNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).symm

/-- Original fixed names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextFixedNameFunctor (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (T.fixed.toFunctor v)
    (fun i => FixedNames (Cctx i) Q (same i) v)
    (fun i => (contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported fixed name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextFixedNameMap
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : FixedNames (Cctx i) Q (same i) v) :
    ((contextFixedNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ p)) =
      T.fixed.map φ v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p) :=
  (contextFixedNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _

/-- The supported fixed declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextFixedNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => FixedNames (Cctx i) Q (same i) v)
      (fun i v => fixedSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ
  map_id i v := (indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map_id i
  map_comp φ ψ v := (indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (fixedSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (fixedSort (P i) Q (same i) v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p)) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextFixedSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = fixedSort (P j) Q (same j) v (T.fixed.map φ v ((contextFixedNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p)) :=
        T.fixed.sort_map φ v _
      _ = fixedSort (P j) Q (same j) v
          ((contextFixedNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ p)) :=
        congrArg (fixedSort (P j) Q (same j) v)
          (indexedContextFixedNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport φ v p).symm
      _ = _ := (contextFixedSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextFixedNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport v).map φ p)).symm

/-- Original parameter names construct their actual supported-input name
functor from the original name correspondence and original retention alone. -/
def indexedContextParameterNameFunctor (A : IndexedContextInput P Q same T U) (v : Q.Vertex) : I ⥤ Type u :=
  equivalentNameFunctor
    (retainedNameFunctor (T.parameter.toFunctor v)
      (fun i => parameterNamesKept (P i) (U i) Q (same i) v)
      (fun φ p kept => A.parameter_names φ v p kept))
    (fun i => ParameterNames (Cctx i) Q (same i) v)
    (fun i => (contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v).symm)

/-- Forgetting the supported parameter name after its actual map reads the
same original declaration-name map, with no new vector/state action. -/
theorem indexedContextParameterNameMap (A : IndexedContextInput P Q same T U)
    {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : ParameterNames (Cctx i) Q (same i) v) :
    ((contextParameterNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val =
      T.parameter.map φ v ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val :=
  congrArg Subtype.val ((contextParameterNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v).apply_symm_apply _)

/-- The supported parameter declaration index is derived from the original
name functor, original α sort map, and the actual retained-name positions. -/
def indexedContextParameterNameIndex (A : IndexedContextInput P Q same T U) :
    OriginalNameIndex Cctx Q same (CTctx A)
      (fun i v => ParameterNames (Cctx i) Q (same i) v)
      (fun i v => parameterSort (Cctx i) Q (same i) v) where
  map φ v := (indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ
  map_id i v := (indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_id i
  map_comp φ ψ v := (indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map_comp φ ψ
  sort_map {i j} φ v p := by
    apply contextSortForget_injective (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
    calc
      _ = Theory.sortMap (T.theory.map φ v).hom
          (sortForget i v (parameterSort (Cctx i) Q (same i) v p)) :=
        indexedContextSortMapForget P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v _
      _ = Theory.sortMap (T.theory.map φ v).hom
          (parameterSort (P i) Q (same i) v ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        congrArg (Theory.sortMap (T.theory.map φ v).hom)
          (contextParameterSortAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v p)
      _ = parameterSort (P j) Q (same j) v (T.parameter.map φ v ((contextParameterNamesAtShape (P i) (U i) (trees i) (closed i) (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) Q (same i) v) p).val) :=
        T.parameter.sort_map φ v _
      _ = parameterSort (P j) Q (same j) v
          ((contextParameterNamesAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v) ((indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).val :=
        congrArg (parameterSort (P j) Q (same j) v)
          (indexedContextParameterNameMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v p).symm
      _ = _ := (contextParameterSortAtShape (P j) (U j) (trees j) (closed j) (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) Q (same j) v
        ((indexedContextParameterNameFunctor P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v).map φ p)).symm

/-- The actual supported finite family has its original complete index:
original α and ranks, both shared endpoint name families, every fixed block,
and each retained independent parameter are all constructed from raw input. -/
def indexedContextOriginalDiagramIndex (A : IndexedContextInput P Q same T U) :
    OriginalDiagramIndex Cctx Q same where
  theory := CTctx A
  rank_map := indexedContextRankMap P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  sharedSource := indexedContextSharedSourceNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  sharedTarget := indexedContextSharedTargetNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  fixed := indexedContextFixedNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
  parameter := indexedContextParameterNameIndex P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
