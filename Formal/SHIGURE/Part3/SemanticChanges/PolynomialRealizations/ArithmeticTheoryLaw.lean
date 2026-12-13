import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheory

/-! # Checking arithmetic theory arrows by ordinary typed substitutions

A translated Law may be among the target equations or follow from those
equations. These sufficient tests for Setting 7.1 do not add data to the
theory category. Their conclusions concern the original quotient arrow.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheory

open CategoryTheory RealizationFamilies

variable {k : Type u} [CommRing k] {S T : ArithmeticTheory k}
  (i : Interpretation S.theory.obj T.theory.obj)

/-- Translate a listed equation, retaining the ordered input positions and output sort. -/
def imageLaw (j : S.index) : ArithmeticEquation k T.theory.obj.signature :=
  ⟨(S.law j).1.map i.onSort, i.onSort (S.law j).2.1,
    translateArithmeticLaw i (S.law j).2.2⟩

/-- An implication on individual structures suffices on all free and locally free tests.
It can use the actual original axioms and any of the additional equations. -/
theorem permitted_of_consequence
    (h : ∀ (A : Structure T.theory.obj.signature), T.theory.obj.Holds A →
      ∀ M : CarrierArithmetic k A, (∀ l, M.Satisfies (T.law l).2.2) →
        ∀ j, M.Satisfies (imageLaw (S := S) (T := T) i j).2.2) :
    Permitted (S := S) (T := T) (ObjectProperty.homMk (Theory.ofInterpretation i)) := by
  apply (permitted_iff (S := S) (T := T) i).mpr
  constructor
  · intro R _ c A a j U _ _
    exact h _ (A.2.evaluate U).property (A.2.val.arithmetic c U) (fun l => a l U) j
  · intro X c A a j Y g
    exact h _ (A.toModel Y g).property (A.str.arithmetic c g) (fun l => a l Y g) j

/-- A purely syntactic check for a retained family, with no assumptions on models. -/
theorem permitted_of_listed
    (listed : ∀ j, ∃ l, T.law l = imageLaw (S := S) (T := T) i j) :
    Permitted (S := S) (T := T) (ObjectProperty.homMk (Theory.ofInterpretation i)) := by
  apply permitted_of_consequence
  intro A _ M h j
  obtain ⟨l, e⟩ := listed j
  rw [← e]
  exact h l

end SHIGURE.PolynomialRealizations.ArithmeticTheory
