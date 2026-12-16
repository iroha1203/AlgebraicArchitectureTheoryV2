import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopySplit
import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverExample

/-! # Two choices of labels for the same single sort -/

noncomputable section
namespace SHIGURE.FiniteCopy.Example
open AlgebraicGeometry CategoryTheory Copying SheafCover.Example

/-- No Laws are required on the one observable sort. -/
def free : Theory := ⟨names, Empty, Empty.elim⟩

/-- Copy the given set of labels. -/
def model (X : Type) : Model free :=
  ⟨⟨fun _ => X, (fun x => nomatch x), (fun x => nomatch x), (fun x => nomatch x),
    (fun x => nomatch x), (fun x => nomatch x)⟩, fun l => nomatch l⟩

/-- Both copies split in Chapter 4, but only the Boolean copy has finite labels. -/
theorem contrast {S : Scheme.{0}} (x : S) :
    split free (constantStructure S (model Bool).obj) ∧
    IsZariskiSplit free (constantStructure S (model ℕ).obj) ∧
    ¬ split free (constantStructure S (model ℕ).obj) := by
  refine ⟨constant free S (model Bool) (fun _ => inferInstanceAs (Finite Bool)),
    isZariskiSplit_constant free (model ℕ), fun h => ?_⟩
  exact @not_finite ℕ inferInstance (finite_at free x (model ℕ) h ())

end SHIGURE.FiniteCopy.Example
