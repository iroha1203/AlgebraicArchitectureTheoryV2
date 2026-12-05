import Formal.SHIGURE.Part1.ProtocolGenerated
import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationResiduals
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedPolynomialReducts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisFamilies

/-! # Finite generating presentations and polynomial diagram coordinates

The finite data of Definition 8.5 consists of vertices, generators and named
parallel path equations. Its category is the original Part I path quotient;
its full morphism sets are not required to be finite. A vertex contributes
its primitive coefficients once, while every generator contributes its whole
matrix. Marked inverse pairs refer to those same generators and relations.

The coefficient records in this file are syntactic data. Independent natural
models and independently supplied natural state maps are defined separately.
-/

universe u v
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory PolynomialRealizations

/-- A finite presentation by generators and named parallel path equations. -/
structure FiniteDiagramPresentation where
  Vertex : Type u
  quiver : Quiver.{u} Vertex
  vertexFinite : Finite Vertex
  generatorFinite : Finite (Σ a : Vertex, Σ b : Vertex, quiver.Hom a b)
  RelationName : Type u
  relationFinite : Finite RelationName
  source : RelationName → Vertex
  target : RelationName → Vertex
  left (r : RelationName) : @Quiver.Path Vertex quiver (source r) (target r)
  right (r : RelationName) : @Quiver.Path Vertex quiver (source r) (target r)

attribute [instance] FiniteDiagramPresentation.quiver
  FiniteDiagramPresentation.vertexFinite FiniteDiagramPresentation.generatorFinite
  FiniteDiagramPresentation.relationFinite

namespace FiniteDiagramPresentation

variable (P : FiniteDiagramPresentation.{u})

/-- All generators, keeping their original source and target vertices. -/
abbrev Edge := Σ a : P.Vertex, Σ b : P.Vertex, a ⟶ b

/-- Exactly the named equations, before closure under categorical composition. -/
inductive NamedRelation : HomRel (Paths P.Vertex)
  | named (r : P.RelationName) : NamedRelation (P.left r) (P.right r)

/-- The full category presented by the finite generators and relations. -/
abbrev Execution := Protocol.Generated.Execution P.NamedRelation

/-- Test the original finite relation family, rather than every quotient arrow. -/
def RespectsRelations {C : Type v} [Category C] (F : Paths P.Vertex ⥤ C) : Prop :=
  ∀ r, F.map (P.left r) = F.map (P.right r)

/-- Descend an independently given action of paths to the genuine path quotient. -/
def descend {C : Type v} [Category C] (F : Paths P.Vertex ⥤ C)
    (h : P.RespectsRelations F) : P.Execution ⥤ C :=
  CategoryTheory.Quotient.lift P.NamedRelation F (by
    intro a b f g related
    cases related with
    | named r => exact h r)

/-- Descent retains the entire original action on every path, of arbitrary length. -/
theorem descend_map_path {C : Type v} [Category C] (F : Paths P.Vertex ⥤ C)
    (h : P.RespectsRelations F) {a b : P.Vertex} (p : Quiver.Path a b) :
    (P.descend F h).map ((CategoryTheory.Quotient.functor P.NamedRelation).map p) =
      F.map p := rfl

/-- A marked fixed identification is two original generators with their two
specified inverse equations. Its matrices are not duplicated into a new layer. -/
structure InverseMark where
  source : P.Vertex
  target : P.Vertex
  hom : source ⟶ target
  inv : target ⟶ source
  hom_inv : P.NamedRelation ((Quiver.Hom.toPath hom).cons inv) Quiver.Path.nil
  inv_hom : P.NamedRelation ((Quiver.Hom.toPath inv).cons hom) Quiver.Path.nil

end FiniteDiagramPresentation

/-- Compose the original fixed theory interpretations along an actual path. -/
def diagramPathInterpretation (P : FiniteDiagramPresentation.{u})
    (T : P.Vertex → Theory.{u})
    (edge : (e : P.Edge) → Interpretation (T e.1) (T e.2.1))
    {a b : P.Vertex} (p : Quiver.Path a b) : Interpretation (T a) (T b) :=
  @Quiver.Path.rec P.Vertex P.quiver a (fun b _ => Interpretation (T a) (T b))
    (Interpretation.identity (T a))
    (fun {b c} _p e ih => (edge ⟨b, c, e⟩).comp ih) b p

/-- The actual coordinate slots: one primitive array per vertex, one full
matrix per generator, and independently retained parameter vectors. -/
abbrev PolynomialDiagramCoordinate (P : FiniteDiagramPresentation.{u})
    (sig : P.Vertex → Signature.{u}) (rank : (v : P.Vertex) → (sig v).SortType → ℕ)
    (degree : (v : P.Vertex) → PrimitiveDegreeBounds (sig v))
    (sortMap : (e : P.Edge) → (sig e.1).SortType → (sig e.2.1).SortType)
    (Parameter : Type u) (parameterVertex : Parameter → P.Vertex)
    (parameterSort : (p : Parameter) → (sig (parameterVertex p)).SortType) :=
  (Σ v : P.Vertex, BoundedPrimitiveCoefficientIndex (rank v) (degree v)) ⊕
    ((Σ e : P.Edge, Σ s : (sig e.1).SortType,
      Fin (rank e.2.1 (sortMap e s)) × Fin (rank e.1 s)) ⊕
      (Σ p : Parameter, Fin (rank (parameterVertex p) (parameterSort p))))

/-- Definition 8.5's original finite polynomial input, at a fixed translation
index. The relation compatibility belongs to the specified translations;
no semantic state map or finished candidate equivalence is assumed here. -/
structure PolynomialDiagramSpec (k : Type u) [CommRing k] where
  shape : FiniteDiagramPresentation.{u}
  signature : shape.Vertex → Signature.{u}
  sortFinite (v : shape.Vertex) : Finite (signature v).SortType
  totalFinite (v : shape.Vertex) : Finite (signature v).Total
  quantityFinite (v : shape.Vertex) : Finite (signature v).Quantity
  relationEmpty (v : shape.Vertex) : IsEmpty (signature v).Rel
  partialEmpty (v : shape.Vertex) : IsEmpty (signature v).Partial
  LawName : shape.Vertex → Type u
  lawFinite (v : shape.Vertex) : Finite (LawName v)
  equation (v : shape.Vertex) : LawName v → ActualPolynomialEquation (signature v)
  rank : (v : shape.Vertex) → (signature v).SortType → ℕ
  degree : (v : shape.Vertex) → PrimitiveDegreeBounds (signature v)
  interpretation : (e : shape.Edge) →
    Interpretation (equationTheory (equation e.1)) (equationTheory (equation e.2.1))
  relationTyping (r : shape.RelationName) :
    (diagramPathInterpretation shape (fun v => equationTheory (equation v))
      interpretation (shape.left r)).Equivalent
        (diagramPathInterpretation shape (fun v => equationTheory (equation v))
          interpretation (shape.right r))
  sharedSorts : (e : shape.Edge) → Set (signature e.1).SortType
  sharedRanks : ∀ (e : shape.Edge) (s : (signature e.1).SortType), s ∈ sharedSorts e →
    rank e.2.1 ((interpretation e).onSort s) = rank e.1 s
  FixedBlock : Type u
  fixedBlockFinite : Finite FixedBlock
  fixedVertex : FixedBlock → shape.Vertex
  fixedSignature : FixedBlock → Signature.{u}
  fixedNames (f : FixedBlock) : Subsignature (fixedSignature f) (signature (fixedVertex f))
  fixedRank : (f : FixedBlock) → (fixedSignature f).SortType → ℕ
  fixedRanks : ∀ (f : FixedBlock) (s : (fixedSignature f).SortType),
    rank (fixedVertex f) ((fixedNames f).val.onSort s) = fixedRank f s
  fixedData (f : FixedBlock) : NaturalStructure k (fixedSignature f) (fixedRank f)
  InverseName : Type u
  inverseFinite : Finite InverseName
  inverseMark : InverseName → shape.InverseMark
  Parameter : Type u
  parameterFinite : Finite Parameter
  parameterVertex : Parameter → shape.Vertex
  parameterSort : (p : Parameter) → (signature (parameterVertex p)).SortType
  EquationName : Type u
  equationFinite : Finite EquationName
  UnitName : Type u
  unitFinite : Finite UnitName
  extraEquation : EquationName → MvPolynomial
    (PolynomialDiagramCoordinate shape signature rank degree
      (fun e => (interpretation e).onSort) Parameter parameterVertex parameterSort) k
  unitValue : UnitName → MvPolynomial
    (PolynomialDiagramCoordinate shape signature rank degree
      (fun e => (interpretation e).onSort) Parameter parameterVertex parameterSort) k

attribute [instance] PolynomialDiagramSpec.sortFinite PolynomialDiagramSpec.totalFinite
  PolynomialDiagramSpec.quantityFinite PolynomialDiagramSpec.relationEmpty
  PolynomialDiagramSpec.partialEmpty PolynomialDiagramSpec.lawFinite
  PolynomialDiagramSpec.fixedBlockFinite PolynomialDiagramSpec.inverseFinite
  PolynomialDiagramSpec.parameterFinite PolynomialDiagramSpec.equationFinite
  PolynomialDiagramSpec.unitFinite

namespace PolynomialDiagramSpec

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)

/-- Each vertex retains its literal required equation theory. -/
abbrev theory (v : P.shape.Vertex) := equationTheory (P.equation v)

/-- The finite full coordinate type; no monomial index is truncated afterwards. -/
abbrev Coordinate := PolynomialDiagramCoordinate P.shape P.signature P.rank P.degree
  (fun e => (P.interpretation e).onSort) P.Parameter P.parameterVertex P.parameterSort

/-- Coordinate finiteness follows from finite vertices, generators, bounded primitive indices
and parameters. -/
instance coordinateFinite : Finite P.Coordinate := by
  unfold Coordinate PolynomialDiagramCoordinate
  infer_instance

/-- Raw coefficients, matrices and parameter values, before any equation or
unit inverse is imposed. Both marked inverse matrices are ordinary edge data. -/
@[ext] structure RawData (R : Type u) where
  coefficients : (v : P.shape.Vertex) → BoundedPrimitiveCoefficientIndex (P.rank v) (P.degree v) → R
  matrices : (e : P.shape.Edge) →
    StateMatrices R (P.interpretation e).onSort (P.rank e.1) (P.rank e.2.1)
  parameters : (p : P.Parameter) → Fin (P.rank (P.parameterVertex p) (P.parameterSort p)) → R

/-- Reading every raw component as its own coordinate introduces no choices. -/
def rawCoordinateEquiv (R : Type u) : P.RawData R ≃ (P.Coordinate → R) where
  toFun x
    | .inl ⟨v, c⟩ => x.coefficients v c
    | .inr (.inl ⟨e, s, i, j⟩) => x.matrices e s i j
    | .inr (.inr ⟨p, i⟩) => x.parameters p i
  invFun x := {
    coefficients := fun v c => x (.inl ⟨v, c⟩)
    matrices := fun e s i j => x (.inr (.inl ⟨e, s, i, j⟩))
    parameters := fun p i => x (.inr (.inr ⟨p, i⟩)) }
  left_inv x := rfl
  right_inv x := by
    funext c
    rcases c with ⟨v, c⟩ | (⟨e, s, i, j⟩ | ⟨p, i⟩) <;> rfl

/-- The complete comparison carrier at this fixed theory index. All its
commutative equations and its groupoid structure belong to CAN-1. -/
abbrev ComparisonMatrices (R : Type u) [CommRing R] :=
  (v : P.shape.Vertex) → PolynomialBasisFamily R (P.rank v)

end PolynomialDiagramSpec

namespace FiniteDiagramExamples

/-- One vertex, one loop, and no named equations: only the generators are finite. -/
def oneLoop : FiniteDiagramPresentation.{0} where
  Vertex := PUnit
  quiver := ⟨fun _ _ => PUnit⟩
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ _ : PUnit, Σ _ : PUnit, PUnit)
    infer_instance
  RelationName := PEmpty
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

local instance : Quiver oneLoop.Vertex := oneLoop.quiver

/-- A path of every natural length in the finite one-loop presentation. -/
def loopPath : ℕ → @Quiver.Path oneLoop.Vertex oneLoop.quiver PUnit.unit PUnit.unit
  | 0 => .nil
  | n + 1 => (loopPath n).cons PUnit.unit

/-- The n-fold loop has length n, retaining arbitrarily long paths in a finite generating
diagram. -/
@[simp] theorem loopPath_length (n : ℕ) : (loopPath n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- The absence of relations allows recovery of the entire original free path. -/
def recoverFreePaths : oneLoop.Execution ⥤ Paths oneLoop.Vertex :=
  oneLoop.descend (𝟭 _) (fun r => nomatch r)

/-- Quotienting this finite presentation retains all arbitrarily long paths. -/
theorem loopExecutions_injective : Function.Injective (fun n =>
    (CategoryTheory.Quotient.functor oneLoop.NamedRelation).map (loopPath n)) := by
  intro n m same
  have paths := congrArg (fun f => recoverFreePaths.map f) same
  have lengths := congrArg Quiver.Path.length paths
  change (loopPath n).length = (loopPath m).length at lengths
  simpa only [loopPath_length] using lengths

/-- Adding one named path equation can identify the loop with the identity. -/
def loopIdentity : FiniteDiagramPresentation.{0} where
  Vertex := oneLoop.Vertex
  quiver := oneLoop.quiver
  vertexFinite := inferInstance
  generatorFinite := inferInstance
  RelationName := PUnit
  relationFinite := inferInstance
  source _ := PUnit.unit
  target _ := PUnit.unit
  left _ := loopPath 1
  right _ := loopPath 0

/-- The independent path action with the identity generator. -/
def identityAction : Paths loopIdentity.Vertex ⥤ Type :=
  Paths.lift { obj := fun _ => ℤ, map := fun _ => id }

/-- The independent path action that increments integers on the one loop. -/
def incrementAction : Paths loopIdentity.Vertex ⥤ Type :=
  Paths.lift { obj := fun _ => ℤ, map := fun _ x => x + 1 }

/-- The actual identity action satisfies the specified generator relation. -/
theorem identityAction_respects : loopIdentity.RespectsRelations identityAction := by
  intro r
  cases r
  rfl

/-- An arbitrary generator action need not satisfy the specified relation. -/
theorem incrementAction_not_respects : ¬ loopIdentity.RespectsRelations incrementAction := by
  intro h
  have atZero := congrFun (h PUnit.unit) (0 : ℤ)
  change (0 : ℤ) + 1 = 0 at atZero
  norm_num at atZero

end FiniteDiagramExamples

end SHIGURE.SemanticChanges.CompletionCandidates
