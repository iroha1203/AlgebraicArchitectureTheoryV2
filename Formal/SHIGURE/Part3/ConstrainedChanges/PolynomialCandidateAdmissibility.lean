import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTypedPresentation

/-! # Invariance of the generated structural equations

The ambient records have operations of the declared degree and actual
fixed identifications. A comparison of these records need not initially
have either endpoint satisfying a written Law. Covariance of typed
evaluation proves that it takes solutions of the Laws to solutions.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory
open SHIGURE.SemanticChanges

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Underlying records before imposing written equations and additional conditions.
The degree of a primitive and invertibility of the fixed frame are part of its type. -/
def rawPresentation (D : DiagramSignature) (k : Type u) [CommRing k] : Presentation D k where
  equationCount := 0
  variableCount := Fin.elim0
  left := fun i => i.elim0
  right := fun i => i.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  unitPolynomial := Fin.elim0

/-- The same structural equations with the additional tests omitted. -/
def Presentation.structuralPart (P : Presentation D k) : Presentation D k :=
  { P with additionalCount := 0, additional := Fin.elim0, unitCount := 0, unitPolynomial := Fin.elim0 }

/-- Forgetting the equations keeps the original natural operations and both frame maps. -/
def SemanticObject.raw {P : Presentation D k} {c : k →+* R} (A : SemanticObject P c) :
    SemanticObject (rawPresentation D k) c :=
  ⟨A.val, A.property.1, fun _ _ _ i => i.elim0, A.property.2.2.1,
    fun i => i.elim0, fun i => i.elim0⟩

/-- The extracted primitive polynomial on any designated fixed declaration
is literally equal at the two endpoints of a comparison. -/
theorem fixed_coefficients_eq {A B : SemanticData D R} (g : SemanticComparison A B)
    (f : {f : Fin D.primitiveCount // D.fixedPrimitive f}) (j : Fin (D.rank (D.output f.val))) :
    A.coefficients.primitive f.val j = B.coefficients.primitive f.val j := by
  let T := MvPolynomial (D.InputCoordinate f.val) R
  have h := g.primitive (S := T) f.val MvPolynomial.X
  have inFixed (i : Fin (D.arity f.val)) :=
    g.fixedSort (S := T) _ (D.fixedPrimitive_input f.val f.property i)
  rw [g.fixedSort _ (D.fixedPrimitive_output f.val f.property)] at h
  simpa only [inFixed, LinearEquiv.refl_apply, Sigma.eta] using congrFun h j

namespace PolynomialDiagramSchema

variable (S : PolynomialDiagramSchema D k) (v : FixedValues D k) (c : k →+* R)

/-- Typed equations transport by applying the injective comparison to both sides.
Taking its inverse gives transfer of an arbitrary assignment at the target. -/
theorem lawsHold_of_comparison {A B : SemanticObject (rawPresentation D k) c} (g : A ⟶ B)
    (ha : S.LawsHold c A.val) : S.LawsHold c B.val := by
  intro T _ _ l x
  let h : B ⟶ A := Groupoid.inv g
  apply h.typedLinear_injective (S := T) _
  rw [SemanticComparison.evalTyped_comm h, SemanticComparison.evalTyped_comm h]
  exact ha T l _

/-- A structure satisfying the original equations transports to a structure
satisfying those equations, before any additional comparison invariant is used. -/
theorem structuralPart_of_comparison {A B : SemanticObject (rawPresentation D k) c} (g : A ⟶ B)
    (ha : SemanticAdmissible (S.generatedPresentation v).structuralPart c A.val) :
    SemanticAdmissible (S.generatedPresentation v).structuralPart c B.val := by
  obtain ⟨laws, fixed⟩ := (S.generated_equations_iff v c A.val).mp ha.2.1
  refine ⟨B.property.1, (S.generated_equations_iff v c B.val).mpr
    ⟨S.lawsHold_of_comparison c g laws, ?_⟩, B.property.2.2.1,
    fun i => i.elim0, fun i => i.elim0⟩
  intro f j
  exact (fixed_coefficients_eq g f j).symm.trans (fixed f j)

/-- The full output predicate is invariant under every ambient comparison.
The sole external invariance assumption concerns the user's additional tests. -/
theorem admissible_of_comparison
    (extra : AdditionalComparisonInvariant (S.generatedPresentation v) c)
    {A B : SemanticObject (rawPresentation D k) c} (g : A ⟶ B)
    (ha : SemanticAdmissible (S.generatedPresentation v) c A.val) :
    SemanticAdmissible (S.generatedPresentation v) c B.val := by
  let P := S.generatedPresentation v
  have sa : SemanticAdmissible P.structuralPart c A.val :=
    ⟨ha.1, ha.2.1, ha.2.2.1, fun i => i.elim0, fun i => i.elim0⟩
  have sb := S.structuralPart_of_comparison v c g sa
  have asyn : SyntaxStructurallyAdmissible P c A.val.coefficients :=
    (extractObject P.structuralPart c ⟨A.val, sa⟩).admissible.structural
  have bsyn : SyntaxStructurallyAdmissible P c B.val.coefficients :=
    (extractObject P.structuralPart c ⟨B.val, sb⟩).admissible.structural
  have cmp : SemanticComparison A.val.coefficients.evaluate B.val.coefficients.evaluate := by
    rw [evaluate_coefficients, evaluate_coefficients]
    exact g
  have conditions := (extra _ _ asyn bsyn (extractComparison cmp)).mp
    ⟨ha.2.2.2.1, ha.2.2.2.2⟩
  exact ⟨sb.1, sb.2.1, sb.2.2.1, conditions.1, conditions.2⟩

end PolynomialDiagramSchema
end SHIGURE.ConstrainedChanges.PolynomialCandidates
