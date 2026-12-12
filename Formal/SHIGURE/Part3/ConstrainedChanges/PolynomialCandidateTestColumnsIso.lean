import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumns
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction

/-! # Reading frames through a vertex isomorphism

## Implementation notes

The actual isomorphism acts bijectively on labelled columns.
Changing the frame on the free source commutes with its action.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent.IndependentMarkedDiagram PolynomialCandidateNativePins

variable {X Y : Scheme.{u}} {A B C D : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (q : Y ⟶ X)

local notation "pull" => nativePolynomialPullback q

/-- Theorem 8.6. Replacing a presentation in Definition 8.5
does not change which labelled columns occur in the image. -/
theorem range_throughIso (u : A ≅ B) (N : X.Modules) {Z : Type*}
    (j : Points N B → Z) : Set.range (j ∘ PolynomialCandidateNativePins.map N u.hom) =
      Set.range j := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨x,rfl⟩
  refine ⟨PolynomialCandidateNativePins.map N u.inv x, ?_⟩
  have h := congrFun (PolynomialCandidateNativePins.map_comp N u.inv u.hom) x
  rw [u.inv_hom_id, PolynomialCandidateNativePins.map_id] at h
  exact congrArg j h.symm

/-- Theorem 8.6. An identified lift in Definition 8.5 retains the
separation of columns by their images on the large diagram. -/
theorem injective_throughIso (u : A ≅ B) (N : X.Modules) {Z : Type*}
    (j : Points N B → Z) (hj : Function.Injective j) :
    Function.Injective (j ∘ PolynomialCandidateNativePins.map N u.hom) := by
  apply hj.comp
  have h : Function.LeftInverse (PolynomialCandidateNativePins.map N u.inv)
      (PolynomialCandidateNativePins.map N u.hom) := by
    intro x
    have e := congrFun (PolynomialCandidateNativePins.map_comp N u.hom u.inv) x
    rw [u.hom_inv_id, PolynomialCandidateNativePins.map_id] at e
    exact e.symm
  exact h.injective

/-- Theorem 8.6. Transport via the identity column preserves
the actual matrix action at any local test of Definition 8.5. -/
theorem testColumns_action (ι : ∀ M : X.Modules, Points M A → Points M B)
    {n : ℕ} (p : Points (Marked.freeModuleSheaf Y n) ((pull).obj A))
    (g : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤)) :
    testColumns q ι _ (frameAction p g) = frameAction (testColumns q ι _ p) g := by
  simp only [testColumns, frameAction, Category.assoc]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
