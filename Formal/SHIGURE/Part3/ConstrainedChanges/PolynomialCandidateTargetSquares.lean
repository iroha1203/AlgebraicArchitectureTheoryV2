import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITerms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMixedTermRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Generate every translated primitive square from its generator's actual state maps -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
open PolynomialDiagramSchema
open SHIGURE.SemanticChanges
variable {D : DiagramSignature} {s t : Fin D.carrierCount} {k R : Type u} [CommRing k] [CommRing R]

/-- A raw state component at the original source and translated target sorts. -/
structure ComponentAt (D : DiagramSignature) (s t : Fin D.carrierCount) where
  edge : Fin D.edgeCount
  source : D.source edge = s
  target : D.target edge = t

namespace ComponentAt
variable (e : ComponentAt D s t)
/-- Apply a named edge to written input coordinates, using the recorded source and target sort
equalities to reindex the coordinates. -/
def term {n : ℕ} (y : Fin (D.rank s) → D.CoordinateTerm k n) (j : Fin (D.rank t)) : D.CoordinateTerm k n :=
  .edge e.edge (fun i => y (Fin.cast (congrArg D.rank e.source) i)) (Fin.cast (congrArg D.rank e.target.symm) j)

/-- Read the edge's natural linear map with domain and codomain reindexed to the named source and
target sorts. -/
def natural (A : SemanticData D R) : NaturalLinearMap R (D.rank s) (D.rank t) :=
  retypeLinear (congrArg D.rank e.source.symm) (congrArg D.rank e.target.symm) (A.edge e.edge)

/-- Evaluating the edge term gives the selected coordinate of the natural edge map applied to the
evaluated input vector. -/
theorem term_eval (c : k →+* R) (A : SemanticData D R) {T : Type u} [CommRing T] [Algebra R T] {n : ℕ}
    (x : Fin n → T) (y : Fin (D.rank s) → D.CoordinateTerm k n) (j : Fin (D.rank t)) :
    A.eval c x (e.term y j) = (e.natural A).run (fun i => A.eval c x (y i)) j := by
  obtain ⟨i,rfl,rfl⟩ := e
  rfl

/-- The reindexed edge map commutes with a semantic comparison on every test algebra. -/
theorem comm {A B : SemanticData D R} (g : SemanticComparison A B)
    {T : Type u} [CommRing T] [Algebra R T] (x : Fin (D.rank s) → T) :
    g.onCarrier t ((e.natural A).run x) = (e.natural B).run (g.onCarrier s x) := by
  obtain ⟨i,rfl,rfl⟩ := e
  exact g.edge i x
end ComponentAt

namespace VertexSignatures
variable (V : VertexSignatures)

/-- Read the typed state component of a generator on a sort at its source vertex. -/
def component (g : Fin V.generatorCount) (s : V.SortAt (V.source g)) :
    ComponentAt V.signature s.val (V.onSort g s).val :=
  ⟨V.state ⟨g,s⟩, V.state_source _, V.state_target _⟩

/-- The type of written replacement terms in the generator's translated input context and output
sort. -/
abbrev Target (k : Type u) (i : V.PreservationIndex) :=
  V.TargetTerm (V.target i.1) k (fun z => V.onSort i.1 (V.sourceInput i z)) (V.onSort i.1 (V.sourceOutput i))

/-- The target context has exactly the original translated argument order. -/
abbrev translatedInput (i : V.PreservationIndex) (a : Fin (V.arity i.2.val)) :=
  V.vectorSort (V.target i.1) (V.onSort i.1 (V.sourceInput i a))

/-- An actual Part I replacement with the original context and result. -/
abbrev OriginalTarget (k : Type u) (i : V.PreservationIndex) :=
  SHIGURE.Term (V.partISignature (V.target i.1) k)
    (finContext (V.translatedInput i)) (V.vectorSort _ (V.onSort i.1 (V.sourceOutput i)))

/-- A literal original replacement or its written polynomial notation.
Both routes have a specified actual Part I term. -/
inductive Replacement (k : Type u) (i : V.PreservationIndex)
  | original (term : V.OriginalTarget k i)
  | written (term : V.Target k i)

variable {V}

/-- The actual original term retained by the presentation. -/
def Replacement.toPartI {i : V.PreservationIndex} : V.Replacement k i → V.OriginalTarget k i
  | .original t => t
  | .written t => t.toPartI

/-- Evaluate the fixed replacement at its ordered vector arguments. -/
def Replacement.value {i : V.PreservationIndex} (p : V.Replacement k i)
    (c : k →+* R) (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]
    (x : ∀ a, Fin (V.rank (V.onSort i.1 (V.sourceInput i a)).val) → T) :
    Fin (V.rank (V.onSort i.1 (V.sourceOutput i)).val) → T :=
  match p with
  | .original t => t.totalValue (partIStructure c A) (finAssignment (V.translatedInput i) x)
  | .written t => t.value c A x

/-- Reading the original term and evaluating the presentation give the same value. -/
theorem Replacement.toPartI_value {i : V.PreservationIndex} (p : V.Replacement k i)
    (c : k →+* R) (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]
    (e : Assignment (V.partICarrier (V.target i.1) T) (finContext (V.translatedInput i))) :
    (p.toPartI).totalValue (partIStructure c A) e =
      p.value c A (partIInputs (Γ := fun a => V.onSort i.1 (V.sourceInput i a)) e) := by
  cases p with
  | original t =>
    change t.totalValue (partIStructure c A) e =
      t.totalValue (partIStructure c A)
        (finAssignment (V.translatedInput i) (fun a => e (finVar (V.translatedInput i) a)))
    rw [finAssignment_extract]
  | written t => exact t.toPartI_value c A e

variable (V)

/-- Choose a typed original or written replacement for every preservation index of the diagram. -/
abbrev PolynomialTranslation (k : Type u) := (i : V.PreservationIndex) → V.Replacement k i

variable {V}

/-- Comparisons carry the value of literal terms as well as written replacements. -/
theorem Replacement.value_comm {i : V.PreservationIndex} (p : V.Replacement k i)
    (c : k →+* R) {A B : SemanticData V.signature R} (g : SemanticComparison A B)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : ∀ a, Fin (V.rank (V.onSort i.1 (V.sourceInput i a)).val) → T) :
    g.onCarrier _ (p.value c A x) =
      p.value c B (fun a => g.onCarrier (V.onSort i.1 (V.sourceInput i a)).val (x a)) := by
  cases p with
  | written t => exact t.value_comm c g x
  | original t =>
    let Γ := V.translatedInput i
    let X : Assignment (V.partICarrier (V.target i.1) T) (finContext Γ) := finAssignment Γ x
    have mapped : X.map (partIComparisonCarrier g) =
        finAssignment Γ (fun a => g.onCarrier (V.onSort i.1 (V.sourceInput i a)).val (x a)) := by
      let Y := X.map (partIComparisonCarrier g)
      refine (finAssignment_extract Γ Y).symm.trans ?_
      apply congrArg (finAssignment Γ)
      funext a
      change g.onCarrier _ (X (finVar Γ a)) = _
      dsimp only [X]
      rw [finAssignment_finVar]
    exact (partIComparison_value_comm c g t X).trans
      (congrArg (t.totalValue (partIStructure c B)) mapped)

variable (V)

/-- Index the generator preservation rows by the original preservation index and a coordinate of
the translated output. -/
abbrev PreservationRows := Σ i : V.PreservationIndex, Fin (V.rank (V.onSort i.1 (V.sourceOutput i)).val)

/-- Original state maps compare original primitive outputs with the actual translated target value. -/
def TargetSquare (i : V.PreservationIndex) (p : V.Replacement k i) (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : V.signature.InputCoordinate i.2.val → T),
    ((V.component i.1 (V.sourceOutput i)).natural A).run (fun j => (A.primitive i.2.val j).run x) =
      p.value c A (fun a => ((V.component i.1 (V.sourceInput i a)).natural A).run (fun z => x ⟨a,z⟩))

/-- Compile the source output and the simultaneous translated inputs into a residual of Definition 8.5. -/
def preservationRow (tr : V.PolynomialTranslation k) (r : V.PreservationRows) : ScalarEquation V.signature k :=
  let i := r.1
  let η := Fintype.equivFin (V.signature.InputCoordinate i.2.val)
  ⟨_, (V.component i.1 (V.sourceOutput i)).term (fun l => .primitive i.2.val (fun a => .variable (η a)) l) r.2,
    buildPartITerm (tr i).toPartI
      (finAssignment (V.translatedInput i)
        (fun a => (V.component i.1 (V.sourceInput i a)).term
          (fun z => .variable (η ⟨a,z⟩)))) r.2⟩

/-- Every generated residual tests the corresponding original square on all algebras and inputs. -/
theorem preservationRows_iff (tr : V.PolynomialTranslation k) (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ r, (V.preservationRow tr r).Holds c A) ↔ ∀ i, V.TargetSquare i (tr i) c A := by
  have atRow (i : V.PreservationIndex) (j : Fin (V.rank (V.onSort i.1 (V.sourceOutput i)).val))
      (T : Type u) [CommRing T] [Algebra R T] (y : Fin (Fintype.card (V.signature.InputCoordinate i.2.val)) → T) :
      let η := Fintype.equivFin (V.signature.InputCoordinate i.2.val)
      (A.eval c y (V.preservationRow tr ⟨i,j⟩).lhs = A.eval c y (V.preservationRow tr ⟨i,j⟩).rhs) ↔
        ((V.component i.1 (V.sourceOutput i)).natural A).run
            (fun l => (A.primitive i.2.val l).run (fun a => y (η a))) j =
          (tr i).value c A (fun a => ((V.component i.1 (V.sourceInput i a)).natural A).run
            (fun z => y (η ⟨a,z⟩))) j := by
    let η := Fintype.equivFin (V.signature.InputCoordinate i.2.val)
    let Γ := V.translatedInput i
    let inputs : Assignment (PartICoordinateInput (v := V.target i.1) k _) (finContext Γ) :=
      finAssignment Γ (fun a => (V.component i.1 (V.sourceInput i a)).term
        (fun z => .variable (η ⟨a,z⟩)))
    have compiled := congrFun (eval_buildPartITerm c A y (tr i).toPartI inputs) j
    have interpreted := congrFun ((tr i).toPartI_value c A
      (inputs.map (evalPartICoordinateInput c A y))) j
    have input_value :
        partIInputs (Γ := fun a => V.onSort i.1 (V.sourceInput i a))
          (inputs.map (evalPartICoordinateInput c A y)) =
          fun a => ((V.component i.1 (V.sourceInput i a)).natural A).run
            (fun z => y (η ⟨a,z⟩)) := by
      funext a z
      change A.eval c y (inputs (finVar Γ a) z) = _
      dsimp only [inputs]
      rw [finAssignment_finVar, ComponentAt.term_eval]
      rfl
    rw [input_value] at interpreted
    change A.eval c y (buildPartITerm (tr i).toPartI inputs j) = _ at compiled
    change (A.eval c y ((V.component i.1 (V.sourceOutput i)).term
      (fun l => .primitive i.2.val (fun a => .variable (η a)) l) j) =
        A.eval c y (buildPartITerm (tr i).toPartI inputs j)) ↔ _
    rw [compiled.trans interpreted, ComponentAt.term_eval]
    rfl
  constructor
  · intro h i T _ _ x
    let η := Fintype.equivFin (V.signature.InputCoordinate i.2.val)
    funext j
    have e := (atRow i j T (fun z => x (η.symm z))).mp (h ⟨i,j⟩ T _)
    have evaluation_at (a : V.signature.InputCoordinate i.2.val) :
        x (η.symm (Fintype.equivFin (V.signature.InputCoordinate i.2.val) a)) = x a :=
      congrArg x (η.symm_apply_apply a)
    simpa only [evaluation_at] using e
  · rintro h ⟨i,j⟩ T _ _ y
    exact (atRow i j T y).mpr (congrFun (h i T _) j)

/-- Any ambient natural linear comparison reflects the translated square of Proposition 7.9. -/
theorem targetSquare_reflect {i : V.PreservationIndex} (p : V.Replacement k i) (c : k →+* R)
    {A B : SemanticData V.signature R} (g : SemanticComparison A B) (h : V.TargetSquare i p c B) :
    V.TargetSquare i p c A := by
  intro T _ _ x
  let out := V.component i.1 (V.sourceOutput i)
  let arg a := V.component i.1 (V.sourceInput i a)
  let y (a : V.signature.InputCoordinate i.2.val) :=
    g.onCarrier (V.input i.2.val a.1) (fun z => x ⟨a.1,z⟩) a.2
  let input a := ((arg a).natural A).run (fun z => x ⟨a,z⟩)
  have transported a : g.onCarrier (V.onSort i.1 (V.sourceInput i a)).val (input a) =
      ((arg a).natural B).run (fun z => y ⟨a,z⟩) :=
    (arg a).comm g _
  apply (g.onCarrier (V.onSort i.1 (V.sourceOutput i)).val).injective
  change g.onCarrier _ ((out.natural A).run _) = g.onCarrier _ (p.value c A input)
  rw [out.comm g]
  have primitive_comm :
      g.onCarrier (V.sourceOutput i).val (fun j => (A.primitive i.2.val j).run x) =
        fun j => (B.primitive i.2.val j).run y :=
    g.primitive (S := T) i.2.val x
  exact (congrArg (out.natural B).run primitive_comm).trans
    ((h T y).trans ((congrArg (p.value c B) (funext transported).symm).trans
      (p.value_comm c g input).symm))

end VertexSignatures
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
