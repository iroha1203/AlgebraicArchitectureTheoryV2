import Formal.SHIGURE.Part4.DoubleDescent.WholeContextComparison
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveExample

/-! # Testing both directions on the shared sheaf sort of Example 10.5 -/

noncomputable section
namespace SHIGURE.WholeContext.Example
open CategoryTheory AlgebraicGeometry MixedSquare.Example Inclusion.Nerve.Example
variable (S : Scheme.{0})

/-- Read the sheaf fields in their own presentation. -/
def direct : Presentation (SheafDecl.rules S isolated) where
  model U := Cat.of (DeclFields.Model (SheafDecl.rules S isolated) U)
  cut h := DeclFields.res _ h
  read _ := 𝟭 _
  equiv _ := by infer_instance
  square _ := Iso.refl _

/-- The comparison really gives descent on the given declaration cover. -/
theorem direct_equiv : ((direct S).compare declarationCover).IsEquivalence :=
  (direct S).compare_equiv _ (SheafDecl.transport S isolated)

/-- A swap is allowed with its inverse. Changing only one orientation
fails on a triple containing both charts. -/
theorem contrast (x : S) :
    (direct S).valid declarationCover
      (Inclusion.Nerve.pack ((declarationData S (swap S)).pairs
        (Inclusion.Native.meets isolated))).obj ∧
    ¬ (direct S).valid declarationCover (broken S) := by
  exact ⟨passes S, fails S x⟩

end SHIGURE.WholeContext.Example
