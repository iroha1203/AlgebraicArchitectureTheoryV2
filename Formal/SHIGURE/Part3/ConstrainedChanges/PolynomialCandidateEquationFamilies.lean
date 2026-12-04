import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTypedPresentation

/-! # Finite families of additional structural equations

Definition 8.5 compiles each class of source declaration separately. Appending
two finite families preserves their original variable types as well as all
matrix, coefficient, frame and unit requirements.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates
open MvPolynomial
open PolynomialDiagramSchema
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- An independently interpreted scalar equation on all coefficient algebras and inputs. -/
def PolynomialDiagramSchema.ScalarEquation.Holds (e : ScalarEquation D k) (c : k →+* R)
    (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin e.arity → T),
    A.eval c x e.lhs = A.eval c x e.rhs

namespace Presentation
variable (P : Presentation D k) {I : Type} [Finite I] (E : I → ScalarEquation D k)

/-- The written scalar row of an existing presentation. -/
def row (i : Fin P.equationCount) : ScalarEquation D k :=
  ⟨P.variableCount i, P.left i, P.right i⟩

/-- Number the disjoint union of original and generated structural equations. -/
def appendEquations : Presentation D k where
  equationCount := Nat.card (Fin P.equationCount ⊕ I)
  variableCount n := ((Sum.elim P.row E) ((Finite.equivFin _).symm n)).arity
  left n := ((Sum.elim P.row E) ((Finite.equivFin _).symm n)).lhs
  right n := ((Sum.elim P.row E) ((Finite.equivFin _).symm n)).rhs
  additionalCount := P.additionalCount
  additional := P.additional
  unitCount := P.unitCount
  unitPolynomial := P.unitPolynomial
  ambientRow n := Sum.elim P.ambientRow (fun _ => False) ((Finite.equivFin _).symm n)

/-- Append prescribed coefficient equations to both the ambient and full presentation.
Additional constraints on the same primitive use the ordinary append operation. -/
def appendIntrinsicEquations : Presentation D k :=
  { P.appendEquations E with
    ambientRow := fun n => Sum.elim P.ambientRow (fun _ => True)
      ((Finite.equivFin (Fin P.equationCount ⊕ I)).symm n) }

/-- A property of the appended scalar rows is equivalent to its two independent families. -/
private theorem forall_append (test : ScalarEquation D k → Prop) :
    (∀ i, test ((P.appendEquations E).row i)) ↔ (∀ i, test (P.row i)) ∧ ∀ i, test (E i) := by
  let ρ := Finite.equivFin (Fin P.equationCount ⊕ I)
  have read (i : Fin (P.appendEquations E).equationCount) :
      (P.appendEquations E).row i = Sum.elim P.row E (ρ.symm i) := by
    rfl
  constructor
  · intro h
    have all (a : Fin P.equationCount ⊕ I) := h (ρ a)
    simp only [read, Equiv.symm_apply_apply] at all
    exact ⟨fun i => all (.inl i), fun i => all (.inr i)⟩
  · rintro ⟨h, h'⟩ i
    rw [read]
    generalize ρ.symm i = a
    rcases a with z | z
    · exact h z
    · exact h' z

/-- Independent admissibility splits into the original conditions and the extra
structural equations on every algebra. -/
theorem semanticAdmissible_append_iff (c : k →+* R) (A : SemanticData D R) :
    SemanticAdmissible (P.appendEquations E) c A ↔
      SemanticAdmissible P c A ∧ ∀ i, (E i).Holds c A := by
  have h := P.forall_append E (fun z => z.Holds c A)
  constructor
  · rintro ⟨hd, he, hf, ha, hu⟩
    obtain ⟨old, new⟩ := h.mp (fun i T _ _ x => he T i x)
    exact ⟨⟨hd, fun T _ _ i x => old i T x, hf, ha, hu⟩, new⟩
  · rintro ⟨⟨hd, he, hf, ha, hu⟩, new⟩
    have all := h.mpr ⟨fun i T _ _ x => he T i x, new⟩
    exact ⟨hd, fun T _ _ i x => all i T x, hf, ha, hu⟩

/-- The assembly domain tests all coefficients of every appended structural residual. -/
theorem syntaxAdmissible_append_iff (c : k →+* R) (A : SyntaxData D R) (t : Fin P.unitCount → R) :
    SyntaxAdmissible (P.appendEquations E) c A t ↔ SyntaxAdmissible P c A t ∧
      ∀ i ν, coeff ν (A.expand c (E i).lhs - A.expand c (E i).rhs) = 0 := by
  have h := P.forall_append E (fun e => ∀ ν, coeff ν (A.expand c e.lhs - A.expand c e.rhs) = 0)
  constructor
  · rintro ⟨hd, he, hf, ha, hu⟩
    obtain ⟨old, new⟩ := h.mp he
    exact ⟨⟨hd, old, hf, ha, hu⟩, new⟩
  · rintro ⟨⟨hd, he, hf, ha, hu⟩, new⟩
    exact ⟨hd, h.mpr ⟨he, new⟩, hf, ha, hu⟩

/-- Marking appended rows for the ambient object space leaves their residuals
and the assembly test unchanged. -/
theorem semanticAdmissible_appendIntrinsic_iff (c : k →+* R) (A : SemanticData D R) :
    SemanticAdmissible (P.appendIntrinsicEquations E) c A ↔
      SemanticAdmissible P c A ∧ ∀ i, (E i).Holds c A :=
  P.semanticAdmissible_append_iff E c A

/-- A numbered structural row selected for the ambient presentation. -/
abbrev AmbientRowIndex := {i : Fin P.equationCount // P.ambientRow i}

/-- The ambient comparison objects satisfy the same marked rows, along with
the degree and inverse-frame conditions common to all semantic records. -/
def comparisonAmbient : Presentation D k where
  equationCount := Nat.card P.AmbientRowIndex
  variableCount n := P.variableCount ((Finite.equivFin P.AmbientRowIndex).symm n).val
  left n := P.left ((Finite.equivFin P.AmbientRowIndex).symm n).val
  right n := P.right ((Finite.equivFin P.AmbientRowIndex).symm n).val
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  unitPolynomial := Fin.elim0

/-- A comparison-ambient object satisfies every selected original row. -/
theorem ambientRow_holds (c : k →+* R) {A : SemanticData D R}
    (h : SemanticAdmissible P.comparisonAmbient c A) (i : P.AmbientRowIndex) :
    (P.row i.val).Holds c A := by
  let ρ := Finite.equivFin P.AmbientRowIndex
  have same : (P.comparisonAmbient).row (ρ i) = P.row i.val := by
    change P.row (ρ.symm (ρ i)).val = P.row i.val
    exact congrArg (fun r : P.AmbientRowIndex => P.row r.val) (ρ.symm_apply_apply i)
  rw [← same]
  exact fun T _ _ x => h.2.1 T (ρ i) x

/-- Recover an ambient record from the common degree and frame conditions
and the independent evaluations of its selected rows. -/
theorem comparisonAmbient_of_rows (c : k →+* R) (A : SemanticData D R)
    (degree : A.coefficients.DegreeBounded)
    (frames : ∀ (T : Type u) [CommRing T] [Algebra R T] a
      (x : Fin (D.rank (D.fixedCarrier a)) → T),
      (A.frame a).run ((A.frameInverse a).run x) = x ∧
        (A.frameInverse a).run ((A.frame a).run x) = x)
    (rows : ∀ i : P.AmbientRowIndex, (P.row i.val).Holds c A) :
    SemanticAdmissible P.comparisonAmbient c A :=
  ⟨degree, fun T _ _ i x => rows ((Finite.equivFin P.AmbientRowIndex).symm i) T x,
    frames, fun i => i.elim0, fun i => i.elim0⟩

/-- Adding ordinary residuals does not restrict the ambient object space. -/
theorem comparisonAmbient_append_iff (c : k →+* R) (A : SemanticData D R) :
    SemanticAdmissible (P.appendEquations E).comparisonAmbient c A ↔
      SemanticAdmissible P.comparisonAmbient c A := by
  let ρ := Finite.equivFin (Fin P.equationCount ⊕ I)
  constructor
  · intro h
    refine P.comparisonAmbient_of_rows c A h.1 h.2.2.1 (fun i => ?_)
    let j : (P.appendEquations E).AmbientRowIndex := ⟨ρ (.inl i.val), by
      change Sum.elim P.ambientRow (fun _ : I => False) (ρ.symm (ρ (.inl i.val)))
      rw [ρ.symm_apply_apply]
      exact i.property⟩
    have same : (P.appendEquations E).row j.val = P.row i.val :=
      congrArg (Sum.elim P.row E) (ρ.symm_apply_apply (.inl i.val))
    rw [← same]
    exact (P.appendEquations E).ambientRow_holds c h j
  · intro h
    refine (P.appendEquations E).comparisonAmbient_of_rows c A h.1 h.2.2.1 (fun j => ?_)
    have hj : Sum.elim P.ambientRow (fun _ : I => False) (ρ.symm j.val) := j.property
    change (Sum.elim P.row E (ρ.symm j.val)).Holds c A
    generalize ρ.symm j.val = i at hj ⊢
    cases i with
    | inl a => exact P.ambientRow_holds c h ⟨a, hj⟩
    | inr a => exact hj.elim

/-- Each of the newly marked rows already holds on the ambient endpoint. -/
theorem intrinsicRows_hold (c : k →+* R) {A : SemanticData D R}
    (h : SemanticAdmissible (P.appendIntrinsicEquations E).comparisonAmbient c A) (i : I) :
    (E i).Holds c A := by
  let ρ := Finite.equivFin (Fin P.equationCount ⊕ I)
  let a : (P.appendIntrinsicEquations E).AmbientRowIndex := ⟨ρ (.inr i), by
    change Sum.elim P.ambientRow (fun _ : I => True) (ρ.symm (ρ (.inr i)))
    rw [ρ.symm_apply_apply]
    exact trivial⟩
  have same : (P.appendIntrinsicEquations E).row a.val = E i :=
    congrArg (Sum.elim P.row E) (ρ.symm_apply_apply (.inr i))
  rw [← same]
  exact (P.appendIntrinsicEquations E).ambientRow_holds c h a

end Presentation

/-- Forget the unmarked laws and additional tests, keeping the underlying
operations and all their ambient coefficient prescriptions. -/
def SemanticObject.toComparisonAmbient {P : Presentation D k} {c : k →+* R}
    (A : SemanticObject P c) : SemanticObject P.comparisonAmbient c :=
  ⟨A.val, A.property.1,
    fun T _ _ i x => A.property.2.1 T ((Finite.equivFin P.AmbientRowIndex).symm i).val x,
    A.property.2.2.1, fun i => i.elim0, fun i => i.elim0⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates
