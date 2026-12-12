import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTestColumns

/-! # The actual state map on pulled test columns

## Implementation notes

Use a representative only to compute the state map. Its descent
is already supplied by the original total category.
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

/-- Theorem 8.6. Pulling back the action on identity columns gives
the original action on arbitrary test modules after base change. -/
theorem testColumns_map (f : A ⟶ B) (N : Y.Modules) :
    testColumns q (fun M => PolynomialCandidateNativePins.map M f) N =
      PolynomialCandidateNativePins.map N ((pull).map f) := by
  rcases A with ⟨T, A⟩
  rcases B with ⟨U, B⟩
  rcases f with ⟨⟨a⟩, f⟩
  revert f
  refine Quotient.inductionOn a ?_
  intro i f
  let α : T ⟶ U := ObjectProperty.homMk (Theory.ofInterpretation i)
  let f₀ : (⟨T, A⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)) ⟶ ⟨U, B⟩ := ⟨α, f⟩
  let f₁ := (pull).map f₀
  funext p
  rcases p with ⟨s, p⟩
  have state : f₁.fiber.onSort s = (Scheme.Modules.pullback q).map (f.onSort s) :=
    eq_of_heq (nativePolynomialPullback_state_heq q f₀ s)
  have before := map_representative (A.str.carrier s) A B i f s (𝟙 _)
  rw [Category.id_comp] at before
  have after := map_representative N (A.pullback q) (B.pullback q) i f₁.fiber s p
  rw [state] at after
  change testColumns q (fun M => PolynomialCandidateNativePins.map M f₀) N ⟨s,p⟩ =
    PolynomialCandidateNativePins.map N f₁ ⟨s,p⟩
  refine Eq.trans ?_ after.symm
  change (⟨(PolynomialCandidateNativePins.map (A.str.carrier s) f₀ ⟨s, 𝟙 _⟩).1,
    p ≫ (Scheme.Modules.pullback q).map
      (PolynomialCandidateNativePins.map (A.str.carrier s) f₀ ⟨s, 𝟙 _⟩).2⟩ :
      Points N ((pull).obj ⟨U, B⟩)) = _
  change PolynomialCandidateNativePins.map (A.str.carrier s) f₀ ⟨s, 𝟙 _⟩ =
    ⟨i.onSort s, f.onSort s⟩ at before
  rw [before]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
