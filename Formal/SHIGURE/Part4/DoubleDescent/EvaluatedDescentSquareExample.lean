import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentDiscrete
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramRecordEquivalenceExamples

/-! # The identification-sensitive square of Example 8.13 under restriction -/

noncomputable section
namespace SHIGURE.EvaluatedDescent.SquareExample
open CategoryTheory ConstrainedChanges EvaluatedDiagramStrictificationExamples
universe u v w t i j k l m n p q

/-- The endpoint before fixing the identification of the lower span. -/
abbrev boundary := squareRecords ⋙ diagramRestriction inclusion

/-- The two-fiber product of the original, independent diagram records. -/
abbrev Solution := ConditionalFiber boundary (Core.mk fixedSquare)
  identificationEvaluation onlyFalse

/-- Reverse the names of the two Boolean values in the local presentation. -/
def rename : Bool ≃ Bool := Equiv.swap true false

/-- Only the renamed image of the original false point is accepted locally. -/
theorem renamed (x : Bool) : x ∈ onlyFalse ↔ rename x ∈ ({true} : Set Bool) := by
  change x = false ↔ rename x = true
  cases x <;> decide

/-- Definition 10.7 holds for the transported subset. Keeping the old
label instead breaks membership preservation at the original false point. -/
theorem locality :
    Local (Discrete.equivalence rename).functor
      (fun x => x.as ∈ onlyFalse) (fun x => x.as ∈ ({true} : Set Bool)) ∧
    ¬ Local (Discrete.equivalence rename).functor
      (fun x => x.as ∈ onlyFalse) (fun x => x.as ∈ onlyFalse) := by
  refine ⟨discrete_local rename onlyFalse {true} renamed, fun h => ?_⟩
  have bad : true = false := (h.test (Discrete.mk false)).mp rfl
  exact Bool.noConfusion bad

/-- The record restrictions are identities, but the values are read in the new labels. -/
def natural :
    MarkedDescent.restrict (F := boundary) (G := boundary) (R := 𝟭 _) (S := 𝟭 _)
      (Iso.refl _) (Iso.refl (Core.mk fixedSquare)) ⋙
      (identificationEvaluation ⋙ (Discrete.equivalence rename).functor) ≅
    identificationEvaluation ⋙ (Discrete.equivalence rename).functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _)

/-- Flipping just the marking moves the same record outside the
allowed subset, even after the changed presentation. -/
theorem rejected :
    let X := endpointFiberObj boundary (Core.mk fixedSquare) originalAllowed.fst.fst
      (Core.isoMk EvaluatedDiagramStrictificationExamples.flip)
    (¬ ∃ x : Solution, x.fst = X) ∧
      ((identificationEvaluation ⋙ (Discrete.equivalence rename).functor).obj X).as ∉
        ({true} : Set Bool) := by
  intro X
  constructor
  · rintro ⟨x,h⟩
    have v : (identificationEvaluation.obj x.fst).as = x.snd.as.val :=
      Discrete.eq_of_hom x.iso.hom
    rw [h] at v
    have hv : x.snd.as.val = false := x.snd.as.property
    exact Bool.noConfusion (show true = false from v.trans hv)
  · change false ≠ true
    decide

/-- Apply the very same transport as in Equation (8.1). -/
def read := conditionalFiberMap (F := boundary) (F' := boundary) (𝟭 _) (𝟭 _) (Iso.refl _)
  (Core.mk fixedSquare) (Core.mk fixedSquare) (Iso.refl _) rename onlyFalse {true}
  (fun x => (renamed x).mp) identificationEvaluation _ natural

/-- The changed presentation preserves the nonidentity witness loop and changes
the allowed value to the selected new label. -/
theorem contrast : read.IsEquivalence ∧ (read.obj originalAllowed).snd.as.val = true ∧
    ∃ f : originalAllowed ⟶ originalAllowed, read.map f ≠ 𝟙 _ := by
  have h : read.IsEquivalence :=
    discrete_equiv (F := boundary) (G := boundary) (R := 𝟭 _) (T := 𝟭 _)
      (Iso.refl _) (Iso.refl _) rename onlyFalse {true} renamed natural
  refine ⟨h, rfl, ?_⟩
  let c := (originalEvaluatedDiagramStrictificationEquivalence inclusion fixedSquare squareRecords
    inclusion_injective identificationEvaluation onlyFalse).functor.map allowedWitnessLoop
  refine ⟨c, fun he => originalAllowed_loop_nonidentity ?_⟩
  exact read.map_injective (he.trans (read.map_id _).symm)

end SHIGURE.EvaluatedDescent.SquareExample
