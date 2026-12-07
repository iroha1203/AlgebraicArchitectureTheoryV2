import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Groupoid.Discrete
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Mathlib.CategoryTheory.Products.Basic

/-! # Original indexed polynomial models in supported contexts

Retype the original selected interpretations and native vertex models using
their retained derivation trees. Original path representatives, comparison
trees and name supports supply the restricted model data. The full endpoint
Isos and their all-algebra state readouts retain the original H and GL maps.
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
