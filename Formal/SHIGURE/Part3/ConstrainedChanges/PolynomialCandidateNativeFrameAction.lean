import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames

/-! # The right action of matrices on labelled columns

## Implementation notes

A frame includes its actual sort. Retain this label under precomposition
so that multiplication in Theorem 8.6 can be read after a theory change.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges RealizationFamilies.Quotient

variable {X : Scheme.{u}} {n : ℕ} {A B C : TotalCategory (sheafPolynomialDiagramSemantics X)}

local notation "L" => Marked.freeModuleSheaf X n
local notation "E" => freeSheafAutomorphismMulEquiv X n

/-- Precompose a labelled family of columns by the indicated GL of
Theorem 8.6, retaining the full sort information of Definition 8.5. -/
def frameAction (p : Points L A) (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) : Points L A :=
  ⟨p.1, ((E).symm G).hom ≫ p.2⟩

/-- The identity matrix of Theorem 8.6 preserves every column. -/
theorem frameAction_one (p : Points L A) : frameAction p 1 = p := by
  simp only [frameAction, map_one]
  change (⟨p.1, 𝟙 L ≫ p.2⟩ : Points L A) = p
  rw [Category.id_comp]

/-- The later comparison is on the left in Theorem 8.6. -/
theorem frameAction_mul (p : Points L A) (H G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    frameAction p (H * G) = frameAction (frameAction p H) G := by
  simp only [frameAction, map_mul, Aut.Aut_mul_def, Iso.trans_hom, Category.assoc]

/-- All mixed arrows of Definition 8.5 act on the target of the
columns. Thus they commute with the action on the free source. -/
theorem frameAction_map (f : A ⟶ B) (p : Points L A) (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤)) :
    map L f (frameAction p G) = frameAction (map L f p) G := by
  simp only [frameAction, map, Category.assoc]

/-- A frame is a faithful test for the GL in Theorem 8.6. -/
theorem frameAction_injective (p : Points L A) (hp : IsIso p.2) :
    Function.Injective (frameAction p) := by
  intro G H h
  have e : ((E).symm G).hom ≫ p.2 = ((E).symm H).hom ≫ p.2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (E).symm.injective (Iso.ext ((cancel_mono p.2).mp e))

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
