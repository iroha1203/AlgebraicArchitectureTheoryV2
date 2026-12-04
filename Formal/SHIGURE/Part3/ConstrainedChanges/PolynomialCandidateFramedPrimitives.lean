import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGeneratedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Framed preservation of the operations of a fixed reference model

The specified polynomial acts on arguments in reference coordinates. The
candidate primitive acts on the original arguments. The output frame compares
these two values in the same reference module on every coefficient algebra.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open MvPolynomial
open PolynomialDiagramSchema
open SHIGURE.SemanticChanges
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Apply a named frame to a tuple expressed in the coordinates of its declared sort. -/
def FrameAt.term {s : Fin D.carrierCount} (a : FrameAt D s) {n : ℕ}
    (args : Fin (D.rank s) → D.CoordinateTerm k n) (j : Fin (D.rank s)) :
    D.CoordinateTerm k n :=
  .frame a.val (fun l => args (Fin.cast (congrArg D.rank a.property) l)) (a.coordinate j)

/-- Evaluate one output coordinate of a written frame application by applying the natural frame to
the evaluated arguments. -/
theorem FrameAt.term_eval {s : Fin D.carrierCount} (a : FrameAt D s) (A : SemanticData D R)
    (c : k →+* R) {T : Type u} [CommRing T] [Algebra R T] {n : ℕ} (x : Fin n → T)
    (args : Fin (D.rank s) → D.CoordinateTerm k n) (j : Fin (D.rank s)) :
    A.eval c x (a.term args j) = (a.natural A).run (fun l => A.eval c x (args l)) j := by
  obtain ⟨a,rfl⟩ := a
  rfl

/-- A semantic comparison commutes with the fixed frame on every test algebra. -/
theorem FrameAt.natural_comm {s : Fin D.carrierCount} (a : FrameAt D s) {A B : SemanticData D R}
    (g : SemanticComparison A B) {T : Type u} [CommRing T] [Algebra R T] (x : Fin (D.rank s) → T) :
    (a.natural B).run (g.onCarrier s x) = (a.natural A).run x := by
  obtain ⟨a,rfl⟩ := a
  exact g.frame a x

/-- Substitute arbitrary coordinate expressions into the chosen polynomial
expression for a reference primitive. -/
def substituteScalar {I : Type} {n : ℕ} (args : I → D.CoordinateTerm k n) :
    PolynomialExpression I k → D.CoordinateTerm k n
  | .scalar a => .scalar a
  | .variable i => args i
  | .add a b => .add (substituteScalar args a) (substituteScalar args b)
  | .mul a b => .mul (substituteScalar args a) (substituteScalar args b)

/-- Evaluate a scalar expression after substituting written coordinate terms by evaluating its
normalized polynomial on the values of those terms. -/
theorem substituteScalar_eval {I : Type} {n : ℕ} (args : I → D.CoordinateTerm k n)
    (p : PolynomialExpression I k) (A : SemanticData D R) (c : k →+* R)
    {T : Type u} [CommRing T] [Algebra R T] (x : Fin n → T) :
    A.eval c x (substituteScalar args p) =
      aeval (fun i => A.eval c x (args i)) (MvPolynomial.map c p.normalize) := by
  induction p with
  | scalar a => simp [substituteScalar, SemanticData.eval, PolynomialExpression.normalize]
  | «variable» i => simp [substituteScalar, PolynomialExpression.normalize]
  | add a b ha hb =>
    simp only [substituteScalar, SemanticData.eval, PolynomialExpression.normalize, map_add, ha, hb]
  | mul a b ha hb =>
    simp only [substituteScalar, SemanticData.eval, PolynomialExpression.normalize, map_mul, ha, hb]

/-- One reference primitive together with the frame of each of its occurrences. -/
structure FramedPrimitive (D : DiagramSignature) (k : Type u) [CommRing k] (p : Fin D.primitiveCount) where
  input : ∀ i, FrameAt D (D.input p i)
  output : FrameAt D (D.output p)
  reference : Fin (D.rank (D.output p)) → MvPolynomial (D.InputCoordinate p) k

namespace FramedPrimitive
variable {p : Fin D.primitiveCount} (f : FramedPrimitive D k p)

/-- Write the output-coordinate equation comparing the framed primitive with the reference
polynomial in the input frames. -/
def equation (j : Fin (D.rank (D.output p))) : ScalarEquation D k :=
  let n := Fintype.equivFin (D.InputCoordinate p)
  ⟨_, f.output.term (fun l => .primitive p (fun i => .variable (n i)) l) j,
    substituteScalar (fun i : D.InputCoordinate p =>
      (f.input i.1).term (fun z => .variable (n ⟨i.1,z⟩)) i.2)
      (PolynomialExpression.encode (f.reference j))⟩

/-- The original forward homomorphism square at an arbitrary algebra. -/
def Holds (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : D.InputCoordinate p → T),
    (f.output.natural A).run (fun j => (A.primitive p j).run x) =
      fun j => aeval (fun i : D.InputCoordinate p => ((f.input i.1).natural A).run
        (fun z => x ⟨i.1,z⟩) i.2) (MvPolynomial.map c (f.reference j))

/-- The output-coordinate equations hold over all test algebras exactly when the framed primitive
agrees with its reference polynomial. -/
theorem equations_iff (c : k →+* R) (A : SemanticData D R) :
    (∀ j, (f.equation j).Holds c A) ↔ f.Holds c A := by
  let n := Fintype.equivFin (D.InputCoordinate p)
  have row (j) (T : Type u) [CommRing T] [Algebra R T] (y : Fin (Fintype.card (D.InputCoordinate p)) → T) :
      (A.eval c y (f.equation j).lhs = A.eval c y (f.equation j).rhs) ↔
      (f.output.natural A).run (fun l => (A.primitive p l).run (fun i => y (n i))) j =
        aeval (fun i : D.InputCoordinate p => ((f.input i.1).natural A).run
          (fun z => y (n ⟨i.1,z⟩)) i.2) (MvPolynomial.map c (f.reference j)) := by
    simp only [equation, FrameAt.term_eval, SemanticData.eval, substituteScalar_eval,
      PolynomialExpression.normalize_encode, n]
  constructor
  · intro h T _ _ x
    funext j
    have e := (row j T (fun i => x (n.symm i))).mp (h j T _)
    simpa only [Equiv.symm_apply_apply] using e
  · intro h j T _ _ y
    exact (row j T y).mpr (congrFun (h T (fun i => y (n i))) j)

/-- The comparison squares for the frames and the original operation transport
the framed primitive square without any premise about reference residuals. -/
theorem reflect (c : k →+* R) {A B : SemanticData D R} (g : SemanticComparison A B)
    (h : f.Holds c B) : f.Holds c A := by
  intro T _ _ x
  let y (i : D.InputCoordinate p) := g.onCarrier (D.input p i.1) (fun z => x ⟨i.1,z⟩) i.2
  have input (i : D.InputCoordinate p) :
      ((f.input i.1).natural B).run (fun z => y ⟨i.1,z⟩) i.2 =
      ((f.input i.1).natural A).run (fun z => x ⟨i.1,z⟩) i.2 :=
    congrFun ((f.input i.1).natural_comm g (fun z => x ⟨i.1,z⟩)) i.2
  rw [← f.output.natural_comm g, g.primitive p x]
  change (f.output.natural B).run (fun j => (B.primitive p j).run y) = _
  rw [h T y, funext input]

end FramedPrimitive
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
