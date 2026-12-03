import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTargetTerms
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
def term {n : ℕ} (y : Fin (D.rank s) → D.CoordinateTerm k n) (j : Fin (D.rank t)) : D.CoordinateTerm k n :=
  .edge e.edge (fun i => y (Fin.cast (congrArg D.rank e.source) i)) (Fin.cast (congrArg D.rank e.target.symm) j)

def natural (A : SemanticData D R) : NaturalLinearMap R (D.rank s) (D.rank t) :=
  retypeLinear (congrArg D.rank e.source.symm) (congrArg D.rank e.target.symm) (A.edge e.edge)

theorem term_eval (c : k →+* R) (A : SemanticData D R) {T : Type u} [CommRing T] [Algebra R T] {n : ℕ}
    (x : Fin n → T) (y : Fin (D.rank s) → D.CoordinateTerm k n) (j : Fin (D.rank t)) :
    A.eval c x (e.term y j) = (e.natural A).run (fun i => A.eval c x (y i)) j := by
  obtain ⟨i,rfl,rfl⟩ := e
  rfl

theorem comm {A B : SemanticData D R} (g : SemanticComparison A B)
    {T : Type u} [CommRing T] [Algebra R T] (x : Fin (D.rank s) → T) :
    g.onCarrier t ((e.natural A).run x) = (e.natural B).run (g.onCarrier s x) := by
  obtain ⟨i,rfl,rfl⟩ := e
  exact g.edge i x
end ComponentAt

namespace VertexSignatures
variable (V : VertexSignatures)

def component (g : Fin V.generatorCount) (s : V.SortAt (V.source g)) :
    ComponentAt V.signature s.val (V.onSort g s).val :=
  ⟨V.state ⟨g,s⟩, V.state_source _, V.state_target _⟩

abbrev Target (k : Type u) (i : V.PreservationIndex) :=
  V.TargetTerm (V.target i.1) k (fun z => V.onSort i.1 (V.sourceInput i z)) (V.onSort i.1 (V.sourceOutput i))

abbrev PolynomialTranslation (k : Type u) := (i : V.PreservationIndex) → V.Target k i

abbrev PreservationRows := Σ i : V.PreservationIndex, Fin (V.rank (V.onSort i.1 (V.sourceOutput i)).val)

/-- Original state maps compare original primitive outputs with the actual translated target value. -/
def TargetSquare (i : V.PreservationIndex) (p : V.Target k i) (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : V.signature.InputCoordinate i.2.val → T),
    ((V.component i.1 (V.sourceOutput i)).natural A).run (fun j => (A.primitive i.2.val j).run x) =
      p.value c A (fun a => ((V.component i.1 (V.sourceInput i a)).natural A).run (fun z => x ⟨a,z⟩))

/-- Compile the source output and the simultaneous translated inputs into a residual of Definition 8.5. -/
def preservationRow (tr : V.PolynomialTranslation k) (r : V.PreservationRows) : ScalarEquation V.signature k :=
  let i := r.1
  let η := Fintype.equivFin (V.signature.InputCoordinate i.2.val)
  ⟨_, (V.component i.1 (V.sourceOutput i)).term (fun l => .primitive i.2.val (fun a => .variable (η a)) l) r.2,
    (tr i).build (fun a => (V.component i.1 (V.sourceInput i a)).term (fun z => .variable (η ⟨a,z⟩))) r.2⟩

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
    simp only [preservationRow, ComponentAt.term_eval, TargetTerm.build_value, SemanticData.eval]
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
theorem targetSquare_reflect {i : V.PreservationIndex} (p : V.Target k i) (c : k →+* R)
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
