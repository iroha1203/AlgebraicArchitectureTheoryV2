import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRestriction

/-! # The two classes of sheaf structures in Setting 10.1

## Implementation notes

Both classes have exactly the primitive structure maps as arrows. We use
full subcategories of the same descent category so that restriction and
the recovery of local inverses can be computed on those maps. The extra
local splitting in the copying case refers to entire native models.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafLaws
open Copying SheafCover

variable {S : Scheme.{u}} (T : Theory.{u}) (C : Scheme.OpenCover.{u} S)

/-- The family of inclusions of interpreted positive formulas, with no splitting condition. -/
def lawful (S : Scheme.{u}) : ObjectProperty (Fiber T.signature S) :=
  fun A => ∀ l, A.holdsLaw (T.law l)

/-- A descent object in the full category of sheaf models. -/
def onCharts : ObjectProperty (Data C T.signature) :=
  fun D => ∀ i, lawful T (C.X i) (D.chart i)

/-- A descent object of Zariski locally split copying models of Chapter 4. -/
def copied : ObjectProperty (Data C T.signature) :=
  fun D => ∀ i, zariskiCopyingProperty T (C.X i) (D.chart i)

end SHIGURE.SheafLaws
