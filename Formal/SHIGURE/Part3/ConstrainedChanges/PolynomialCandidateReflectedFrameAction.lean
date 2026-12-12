import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction

/-! # Recovering comparison matrices on retained columns

## Implementation notes

Only the source column needs a chosen lift. Acting by the inverse
matrix on its image constructs the target lift in the same square.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges PolynomialCandidateNativePins

variable {X : Scheme.{u}} {n : ℕ} {A B C D : TotalCategory (sheafPolynomialDiagramSemantics X)}

local notation "L" => Marked.freeModuleSheaf X n

/-- Theorem 8.6, steps 4 and 5. An injective equivariant inclusion of
target columns reflects the comparison matrix on each retained source. -/
theorem reflectedFrameAction (f : A ⟶ B) (g : C ⟶ D)
    (ι : Points L A → Points L C) (κ : Points L B → Points L D)
    (hκ : Function.Injective κ)
    (act : ∀ y H, κ (frameAction y H) = frameAction (κ y) H)
    (comm : ∀ x, κ (PolynomialCandidateNativePins.map L f x) =
      PolynomialCandidateNativePins.map L g (ι x))
    (p : Points L C) (t : Points L D) (ht : IsIso t.2) (hp : p ∈ Set.range ι)
    (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤))
    (hG : PolynomialCandidateNativePins.map L g p = frameAction t G) :
    ∃ x y, ι x = p ∧ κ y = t ∧ ∀ H,
      PolynomialCandidateNativePins.map L f x = frameAction y H ↔ H = G := by
  obtain ⟨x, hx⟩ := hp
  have hxG : κ (PolynomialCandidateNativePins.map L f x) = frameAction t G := by
    rw [comm, hx, hG]
  let y := frameAction (PolynomialCandidateNativePins.map L f x) G⁻¹
  have hy : κ y = t := by
    unfold y
    rw [act, hxG, ← frameAction_mul, mul_inv_cancel, frameAction_one]
  refine ⟨x, y, hx, hy, fun H => ?_⟩
  rw [← hκ.eq_iff, act, hy, hxG, (frameAction_injective t ht).eq_iff, eq_comm]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
