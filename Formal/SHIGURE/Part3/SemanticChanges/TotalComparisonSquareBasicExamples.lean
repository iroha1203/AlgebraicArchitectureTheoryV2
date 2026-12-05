import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquares
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples

/-! # Nonidentity endpoint comparisons of noninvertible actual changes

Both theory endpoints swap the original Bool sorts, and both state endpoints
negate the independent Bool carriers. Two separately specified constant changes
have a square; keeping the same change instead fails the state equation.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TotalComparisonSquareBasicExamples

open CategoryTheory SetTotalIsoExamples

/-- Four independently admissible endpoint isomorphisms, all chosen nonidentity. -/
def comparisons : TotalComparisonData setTheorySemantics
    booleanTotal booleanTotal booleanTotal booleanTotal :=
  ⟨endpointData carrierNegation, endpointData carrierNegation⟩

/-- The first original change sends every original carrier value to false. -/
def changeFalse : booleanTotal ⟶ booleanTotal := collapse

/-- The second original change is independently specified as constant true. -/
def changeTrue : booleanTotal ⟶ booleanTotal :=
  (rawChange swapInterpretation (fun _ => true)).toTotalHom

/-- The original first change is noninvertible despite its invertible theory component. -/
theorem changeFalse_not_isIso : ¬ IsIso changeFalse := collapse_not_isIso

/-- The endpoint theory comparison is nonidentity in the actual quotient category. -/
theorem source_theory_nonidentity : comparisons.source.theoryIso.hom ≠ 𝟙 booleanTheory :=
  theorySwap_nonidentity

/-- The actual state comparison negates a concrete original carrier point. -/
theorem source_state_negation :
    comparisons.source.stateIso.hom.hom.onSort false false = true := rfl

/-- The theory square holds independently of the state equation. -/
theorem theory_square : comparisons.TheorySquare changeFalse changeTrue := rfl

/-- Abstract same-base composition compares the original model maps before the common κ.
Keeping the model and the base arrow abstract avoids expanding concrete pseudofunctor data. -/
private theorem sameBase_square {T : Theory.{u}} (A : Model T) (u : T ⟶ T)
    (a b h k : A ⟶ (Theory.modelPullback u).obj A)
    (e : a ≫ (Theory.modelPullback u).map k = h ≫ (Theory.modelPullback u).map b) :
    let X := TotalModel.ofModel T A
    let mk := fun f : A ⟶ (Theory.modelPullback u).obj A =>
      TotalModel.homMk (A := X) (B := X) u f
    mk a ≫ mk k = mk h ≫ mk b := by
  let X := TotalModel.ofModel T A
  let mk := fun f : A ⟶ (Theory.modelPullback u).obj A =>
    TotalModel.homMk (A := X) (B := X) u f
  change mk a ≫ mk k = mk h ≫ mk b
  apply Pseudofunctor.CoGrothendieck.Hom.ext (mk a ≫ mk k) (mk h ≫ mk b) rfl
  simp only [eqToHom_refl, Category.comp_id]
  change a ≫ ((Theory.modelPullback u).map k ≫ _) =
    h ≫ ((Theory.modelPullback u).map b ≫ _)
  rw [← Category.assoc, ← Category.assoc, e]
  rfl

/-- On the original actual models, constant true after negation equals negation after false. -/
private theorem positive_total_square :
    comparisons.source.toHom ≫ changeTrue = changeFalse ≫ comparisons.target.toHom := by
  exact sameBase_square booleanModel theorySwap.hom (stateIso carrierNegation).hom
    (stateIso carrierNegation).hom (rawChange swapInterpretation (fun _ => false)).toModelHom
    (rawChange swapInterpretation (fun _ => true)).toModelHom (by
      apply Model.hom_ext
      intro s x
      rfl)

/-- The two explicit component equations hold for the independently given noninvertible changes. -/
theorem positive_square : comparisons.Square changeFalse changeTrue :=
  (comparisons.square_iff changeFalse changeTrue).2 positive_total_square

/-- The independently specified original changes have different whole state maps. -/
private theorem changes_distinct : changeFalse ≠ changeTrue := by
  intro h
  have hs := Pseudofunctor.CoGrothendieck.Hom.congr h
  simp only [eqToHom_refl, Category.comp_id] at hs
  have value := congrArg
    (fun k : booleanModel ⟶ (Theory.modelPullback theorySwap.hom).obj booleanModel =>
      k.hom.onSort false false) hs
  exact Bool.false_ne_true value

/-- The theory equation still holds when both changes are the same constant-false change. -/
theorem negative_theory_equation : comparisons.TheorySquare changeFalse changeFalse := rfl

/-- All four endpoint comparisons are invertible, yet the original state square can fail. -/
theorem negative_state_square : ¬comparisons.Square changeFalse changeFalse := by
  intro h
  apply changes_distinct
  exact (cancel_epi (comparisons.source.toIso).hom).1
    (((comparisons.square_iff changeFalse changeFalse).1 h).trans positive_total_square.symm)

/-- The explicitly transported state equation fails despite the valid theory equation. -/
theorem state_equation_fails :
    ¬comparisons.StateSquare changeFalse changeFalse negative_theory_equation := by
  intro h
  exact negative_state_square ⟨negative_theory_equation, h⟩

/-- An independent original constant change has identity theory, not the swapped theory. -/
def changeIdentityTheory : booleanTotal ⟶ booleanTotal :=
  (rawChange (Interpretation.identity booleanTheory) (fun _ => false)).toTotalHom

/-- The same endpoint isomorphisms can independently fail the theory equation. -/
theorem theory_equation_fails :
    ¬comparisons.TheorySquare changeIdentityTheory changeFalse := by
  intro h
  change (𝟙 booleanTheory) ≫ theorySwap.hom = theorySwap.hom ≫ theorySwap.hom at h
  rw [Category.id_comp] at h
  have twice : theorySwap.hom ≫ theorySwap.hom = 𝟙 booleanTheory := theorySwap.hom_inv_id
  exact theorySwap_nonidentity (h.trans twice)

/-- Failure of the independent theory equation prevents these given endpoint data from comparing. -/
theorem negative_theory_square : ¬comparisons.Square changeIdentityTheory changeFalse := by
  rintro ⟨q, _⟩
  exact theory_equation_fails q

end SHIGURE.SemanticChanges.TotalComparisonSquareBasicExamples
