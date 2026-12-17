import Mathlib.Algebra.Group.Equiv.TypeTags
import Formal.SHIGURE.Part4.Ariadne.CycleTableShear
import Formal.SHIGURE.Part4.Ariadne.CycleTableStraight
import Formal.SHIGURE.Part4.Ariadne.CycleClassAut

/-! # Automorphism groups at every permission set of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (S : Set design.Candidate)

/-- Only horizontal translations survive for the shear. -/
def shearAut (a : Repairs shear S) : Aut a ≃* Multiplicative F :=
  (autEquiv shear S a).trans (AddEquiv.toMultiplicative shearFixed.toAddEquiv)

/-- All translations survive for the identity. -/
def straightAut (a : Repairs straight S) : Aut a ≃* Multiplicative A :=
  (autEquiv straight S a).trans (AddEquiv.toMultiplicative straightFixed.toAddEquiv)

end SHIGURE.Ariadne.RoundTrip
