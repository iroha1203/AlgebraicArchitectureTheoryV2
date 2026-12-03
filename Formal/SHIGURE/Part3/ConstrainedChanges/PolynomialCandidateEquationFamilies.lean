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

end Presentation
end SHIGURE.ConstrainedChanges.PolynomialCandidates
