import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives

/-! # Coefficient prescriptions on the original primitive labels

The coefficient of an original operation is prescribed independently of
whether its input and output sorts belong to a fixed partial signature.
Comparisons retain the actual commutation square of that operation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open MvPolynomial PolynomialDiagramSchema SHIGURE.SemanticChanges

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- The specified polynomial values on a finite family of original operations. -/
structure PrescribedCoefficients (D : DiagramSignature) (k : Type u) [CommRing k] where
  count : ℕ
  primitive : Fin count → Fin D.primitiveCount
  value (i : Fin count) : Fin (D.rank (D.output (primitive i))) →
    MvPolynomial (D.InputCoordinate (primitive i)) k

namespace PrescribedCoefficients

/-- The original operations have no coefficient prescriptions. -/
def empty (D : DiagramSignature) (k : Type u) [CommRing k] : PrescribedCoefficients D k :=
  ⟨0, Fin.elim0, fun i => i.elim0⟩

variable (F : PrescribedCoefficients D k)

/-- Each prescribed primitive contributes one row per output coordinate. -/
abbrev RowIndex := Σ i : Fin F.count, Fin (D.rank (D.output (F.primitive i)))

/-- Compile one original operation component against its specified value. -/
def row (r : F.RowIndex) : ScalarEquation D k :=
  let n := Fintype.equivFin (D.InputCoordinate (F.primitive r.1))
  ⟨_, .primitive (F.primitive r.1) (fun i => .variable (n i)) r.2,
    substituteScalar (fun i => .variable (n i)) (PolynomialExpression.encode (F.value r.1 r.2))⟩

/-- The original natural operation takes its specified value at every input
over every test algebra. -/
def Holds (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (r : F.RowIndex) (T : Type u) [CommRing T] [Algebra R T]
    (x : D.InputCoordinate (F.primitive r.1) → T),
    (A.primitive (F.primitive r.1) r.2).run x =
      MvPolynomial.aeval x (MvPolynomial.map c (F.value r.1 r.2))

/-- The scalar rows detect the specified natural operations. -/
theorem rows_iff (c : k →+* R) (A : SemanticData D R) :
    (∀ r, (F.row r).Holds c A) ↔ F.Holds c A := by
  have test (r : F.RowIndex) (T : Type u) [CommRing T] [Algebra R T]
      (x : Fin (F.row r).arity → T) :
      A.eval c x (F.row r).lhs = A.eval c x (F.row r).rhs ↔
        (A.primitive (F.primitive r.1) r.2).run
          (fun i => x (Fintype.equivFin _ i)) =
          MvPolynomial.aeval (fun i => x (Fintype.equivFin _ i))
            (MvPolynomial.map c (F.value r.1 r.2)) := by
    simp only [row, SemanticData.eval, substituteScalar_eval, PolynomialExpression.normalize_encode]
  constructor
  · intro h r T _ _ x
    let n := Fintype.equivFin (D.InputCoordinate (F.primitive r.1))
    have e := (test r T (fun i => x (n.symm i))).mp (h r T _)
    simpa only [n, Equiv.symm_apply_apply] using e
  · intro h r T _ _ x
    exact (test r T x).mpr (h r T _)

/-- Evaluating at the general element recovers the exact specified coefficients. -/
theorem holds_iff_coefficients (c : k →+* R) (A : SemanticData D R) :
    F.Holds c A ↔ ∀ r : F.RowIndex,
      A.coefficients.primitive (F.primitive r.1) r.2 = MvPolynomial.map c (F.value r.1 r.2) := by
  constructor
  · intro h r
    have e := h r (MvPolynomial (D.InputCoordinate (F.primitive r.1)) R) MvPolynomial.X
    change A.coefficients.primitive (F.primitive r.1) r.2 =
      MvPolynomial.aeval MvPolynomial.X (MvPolynomial.map c (F.value r.1 r.2)) at e
    simpa only [MvPolynomial.aeval_X_left_apply] using e
  · intro h r T _ _ x
    change NaturalPolynomialMap.run (A.primitive (F.primitive r.1)) x r.2 = _
    rw [NaturalPolynomialMap.run_eq_aeval]
    exact congrArg (MvPolynomial.aeval x) (h r)

end PrescribedCoefficients
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
