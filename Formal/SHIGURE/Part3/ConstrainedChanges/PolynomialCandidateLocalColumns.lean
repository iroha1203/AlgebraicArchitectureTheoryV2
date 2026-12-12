import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinPullback

/-! # Testing a global comparison against a local module map

## Implementation notes

A free frame need only exist after restriction. In Theorem 8.6 we
therefore first transport an arbitrary source module and only then
precompose by a local frame.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges

variable {X Y : Scheme.{u}} {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (q : Y ⟶ X) {M : X.Modules} {N : Y.Modules} (p : N ⟶ (Scheme.Modules.pullback q).obj M)

/-- Theorem 8.6 tests the pulled map on a local frame without
requiring a global frame for the original source. -/
def localColumns (x : Points M A) : Points N ((nativePolynomialPullback q).obj A) :=
  ⟨x.1, p ≫ (Scheme.Modules.pullback q).map x.2⟩

/-- Restriction to any scheme and precomposition by local columns
commute with the entire mixed arrow of Definition 8.5. -/
theorem localColumns_map (H : A ⟶ B) (x : Points M A) :
    map N ((nativePolynomialPullback q).map H) (localColumns q p x) =
      localColumns q p (map M H x) := by
  rcases A with ⟨T, A⟩
  rcases B with ⟨U, B⟩
  rcases H with ⟨⟨a⟩, H⟩
  revert H
  refine Quotient.inductionOn a ?_
  intro i H
  rcases x with ⟨s, x⟩
  let α : T ⟶ U := ObjectProperty.homMk (Theory.ofInterpretation i)
  let H₀ : (⟨T, A⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)) ⟶ ⟨U, B⟩ := ⟨α, H⟩
  let H₁ := (nativePolynomialPullback q).map H₀
  have state : H₁.fiber.onSort s = (Scheme.Modules.pullback q).map (H.onSort s) :=
    eq_of_heq (nativePolynomialPullback_state_heq q H₀ s)
  have after := map_representative N (A.pullback q) (B.pullback q) i H₁.fiber s
    (p ≫ (Scheme.Modules.pullback q).map x)
  change map N H₁ (localColumns q p (A := ⟨T, A⟩) ⟨s, x⟩) =
    localColumns q p (map M H₀ ⟨s, x⟩)
  rw [map_representative M A B i H s x]
  change map N (⟨α, H₁.fiber⟩ : (⟨T, A.pullback q⟩ :
      TotalCategory (sheafPolynomialDiagramSemantics Y)) ⟶ ⟨U, B.pullback q⟩)
    ⟨s, p ≫ (Scheme.Modules.pullback q).map x⟩ =
    ⟨i.onSort s, p ≫ (Scheme.Modules.pullback q).map (x ≫ H.onSort s)⟩
  rw [after, state, Functor.map_comp, Category.assoc]

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
