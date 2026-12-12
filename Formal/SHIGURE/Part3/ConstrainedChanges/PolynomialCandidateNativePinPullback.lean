import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNativePullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor

/-! # Actual coefficient pullback of arbitrary native labelled columns -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y : Scheme.{u}}

/-- Use the canonical comparison of the prescribed free source and the
actual pulled column. The original native sort is unchanged. -/
def pullbackPoint (f : Y ⟶ X) (n : ℕ)
    {A : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (p : Points (Marked.freeModuleSheaf X n) A) :
    Points (Marked.freeModuleSheaf Y n) ((nativePolynomialPullback f).obj A) :=
  ⟨p.1, pullFreeColumn f p.2⟩

/-- Arbitrary native mixed arrows and actual pulled columns commute,
including arbitrary quotient-theory labels and rectangular state maps. -/
theorem pullbackPoint_map (f : Y ⟶ X) (n : ℕ)
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (H : A ⟶ B)
    (p : Points (Marked.freeModuleSheaf X n) A) :
    pullbackPoint f n (map (Marked.freeModuleSheaf X n) H p) =
      map (Marked.freeModuleSheaf Y n) ((nativePolynomialPullback f).map H) (pullbackPoint f n p) := by
  rcases A with ⟨T, A⟩
  rcases B with ⟨U, B⟩
  rcases H with ⟨⟨a⟩, H⟩
  revert H
  refine Quotient.inductionOn a ?_
  intro i H
  rcases p with ⟨s, p⟩
  let α : T ⟶ U := ObjectProperty.homMk (Theory.ofInterpretation i)
  let H₀ : (⟨T, A⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)) ⟶ ⟨U, B⟩ := ⟨α, H⟩
  let H₁ := (nativePolynomialPullback f).map H₀
  have before := map_representative (Marked.freeModuleSheaf X n) A B i H s p
  have after := map_representative (Marked.freeModuleSheaf Y n) (A.pullback f) (B.pullback f)
    i H₁.fiber s (pullFreeColumn f p)
  change pullbackPoint f n (map (Marked.freeModuleSheaf X n) H₀ ⟨s, p⟩) =
    map (Marked.freeModuleSheaf Y n) H₁ ⟨s, pullFreeColumn f p⟩
  rw [before]
  change (⟨i.onSort s, pullFreeColumn f (p ≫ H.onSort s)⟩ :
      Points (Marked.freeModuleSheaf Y n) ((nativePolynomialPullback f).obj ⟨U, B⟩)) = _
  have state : H₁.fiber.onSort s = (Scheme.Modules.pullback f).map (H.onSort s) :=
    eq_of_heq (nativePolynomialPullback_state_heq f H₀ s)
  change _ = map (Marked.freeModuleSheaf Y n)
    (⟨α, H₁.fiber⟩ : (⟨T, A.pullback f⟩ :
      TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨U, B.pullback f⟩)
    ⟨s, pullFreeColumn f p⟩
  rw [after, state, pullFreeColumn_comp]

/-- Coefficient transport of the pin object is a natural transformation
on the actual total scheme category. -/
def pullbackPoints (f : Y ⟶ X) (n : ℕ) :
    functor (Marked.freeModuleSheaf X n) ⟶
      nativePolynomialPullback f ⋙ functor (Marked.freeModuleSheaf Y n) where
  app _ := pullbackPoint f n
  naturality := by
    intro A B H
    exact funext (pullbackPoint_map f n H)

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
