import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramLedgerExamples

/-! # Original ledger split-coordinate interchange -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
open PolynomialRealizations LedgerWholeComparisons

/-- State map for the ledger comparison in Example 8.7. Reversing the two positions gives the split
permutation uniformly over all coefficient algebras. -/
def ledgerSplitSwap {S : Type} (x : Fin 2 → S) : Fin 2 → S :=
  fun j => x j.rev

/-- The one nonidentity state component exchanges the split coordinates.
The atomic state and both original fixed roles have identity maps. -/
def ledgerSwapStateFamily : NaturalLinearStateFamily ℤ id ledgerRank ledgerRank
  | .split =>
    { app := fun S _ _ =>
        LinearMap.pi fun j : ULift (Fin 2) =>
          LinearMap.proj (R := S) (φ := fun _ => S) ⟨j.down.rev⟩
      naturality := fun _ _ _ => rfl }
  | .single | .parameter | .value =>
    { app := fun _ _ _ => LinearMap.id
      naturality := fun _ _ _ => rfl }

/-- The original split carrier reads the coordinate exchange literally. -/
theorem ledgerSwapStateFamily_split (S : Type) [CommRing S] [Algebra ℤ S]
    (x : Fin 2 → S) :
    ledgerSwapStateFamily.app S .split x = ledgerSplitSwap x := rfl

/-- Component calculation for Example 8.7. The identity at the single balance lets the split swap be
tested against the ledger maps. -/
theorem ledgerSwapStateFamily_single (S : Type) [CommRing S] [Algebra ℤ S]
    (x : Fin 1 → S) :
    ledgerSwapStateFamily.app S .single x = x := rfl

/-- The original fixed external parameter carrier is unchanged. -/
theorem ledgerSwapStateFamily_parameter (S : Type) [CommRing S] [Algebra ℤ S]
    (x : Fin 1 → S) :
    ledgerSwapStateFamily.app S .parameter x = x := rfl

/-- The original fixed observed-value carrier is unchanged. -/
theorem ledgerSwapStateFamily_value (S : Type) [CommRing S] [Algebra ℤ S]
    (x : Fin 1 → S) :
    ledgerSwapStateFamily.app S .value x = x := rfl

/-- The two original coordinates are restored by the same exchange. -/
private theorem ledgerSwapStateFamily_comp_self :
    ledgerSwapStateFamily.comp ledgerSwapStateFamily =
      identityLinearStateFamily ℤ ledgerRank := by
  apply NaturalLinearStateFamily.ext
  intro S _ _ s x
  rw [NaturalLinearStateFamily.comp_app]
  cases s with
  | split =>
    simp only [id_eq, ledgerSwapStateFamily_split, identityLinearStateFamily_apply]
    exact funext fun j => congrArg x (Fin.rev_rev j)
  | single => rfl
  | parameter => rfl
  | value => rfl

/-- The full original state comparison has the same swap as inverse. -/
def ledgerSwapStateIso : NaturalLinearStateIso ℤ ledgerRank where
  hom := ledgerSwapStateFamily
  inv := ledgerSwapStateFamily
  hom_inv_id := ledgerSwapStateFamily_comp_self
  inv_hom_id := ledgerSwapStateFamily_comp_self

end SHIGURE.ConstrainedChanges.OriginalPolynomialExecutionExamples
end
