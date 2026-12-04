import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives

/-! # Reference squares for scalar components of original quantities

A scalar component has the coefficient sort as its codomain. The input
coordinates change by the original frames, while the arrow on the coefficient
sort is the identity. Its preservation is checked alongside the vector
primitive's square, using the same reference operation coefficients.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.FramedPrimitive

open MvPolynomial PolynomialDiagramSchema SHIGURE.SemanticChanges

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable {p : Fin D.primitiveCount} (f : FramedPrimitive D k p)

/-- The same reference primitive component, with the identity on the
coefficient sort in place of the output vector frame. -/
def componentEquation (j : Fin (D.rank (D.output p))) : ScalarEquation D k :=
  let n := Fintype.equivFin (D.InputCoordinate p)
  ⟨_, .primitive p (fun i => .variable (n i)) j, (f.equation j).rhs⟩

/-- The original scalar quantity to reference quantity square. -/
def ComponentHolds (c : k →+* R) (A : SemanticData D R) (j : Fin (D.rank (D.output p))) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : D.InputCoordinate p → T),
    (A.primitive p j).run x =
      aeval (fun i : D.InputCoordinate p => ((f.input i.1).natural A).run
        (fun z => x ⟨i.1, z⟩) i.2) (MvPolynomial.map c (f.reference j))

/-- The component row detects its independent scalar preservation square. -/
theorem componentEquation_iff (c : k →+* R) (A : SemanticData D R) (j : Fin (D.rank (D.output p))) :
    (f.componentEquation j).Holds c A ↔ f.ComponentHolds c A j := by
  let n := Fintype.equivFin (D.InputCoordinate p)
  have test (T : Type u) [CommRing T] [Algebra R T]
      (x : Fin (Fintype.card (D.InputCoordinate p)) → T) :
      A.eval c x (f.componentEquation j).lhs = A.eval c x (f.componentEquation j).rhs ↔
        (A.primitive p j).run (fun i => x (n i)) =
          aeval (fun i : D.InputCoordinate p => ((f.input i.1).natural A).run
            (fun z => x (n ⟨i.1, z⟩)) i.2) (MvPolynomial.map c (f.reference j)) := by
    simp only [componentEquation, equation, FrameAt.term_eval, SemanticData.eval,
      substituteScalar_eval, PolynomialExpression.normalize_encode, n]
  constructor
  · intro h T _ _ x
    have eq := (test T (fun i => x (n.symm i))).mp (h T _)
    simpa only [Equiv.symm_apply_apply] using eq
  · intro h T _ _ x
    exact (test T x).mpr (h T _)

/-- The scalar square transports by the full candidate comparison. Its
output-coordinate condition comes from the original named quantity type. -/
theorem componentReflect (c : k →+* R) {A B : SemanticData D R}
    (g : SemanticComparison A B) (fixed : D.fixedSort (D.output p)) (j : Fin (D.rank (D.output p)))
    (h : f.ComponentHolds c B j) :
    f.ComponentHolds c A j := by
  intro T _ _ x
  let y (i : D.InputCoordinate p) := g.onCarrier (D.input p i.1) (fun z => x ⟨i.1, z⟩) i.2
  have primitive : (A.primitive p j).run x = (B.primitive p j).run y := by
    have eq := g.primitive p x
    rw [g.fixedSort (D.output p) fixed] at eq
    exact congrFun eq j
  have input (i : D.InputCoordinate p) :
      ((f.input i.1).natural B).run (fun z => y ⟨i.1, z⟩) i.2 =
        ((f.input i.1).natural A).run (fun z => x ⟨i.1, z⟩) i.2 :=
    congrFun ((f.input i.1).natural_comm g (fun z => x ⟨i.1, z⟩)) i.2
  exact primitive.trans ((h T y).trans
    (congrArg (fun v : D.InputCoordinate p → T => aeval v (MvPolynomial.map c (f.reference j)))
      (funext input)))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.FramedPrimitive
