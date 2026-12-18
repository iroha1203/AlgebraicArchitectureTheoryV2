import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalRaw
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits

/-! # The quotient sheaf of rings in (12.6)

## Implementation notes

Use sheafification in commutative rings so that multiplication of
two kernel sections in the middle sheaf is defined. Only local
representatives follow from the unit of sheafification. Surjectivity
on sections of the original domain is not used.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)

/-- Form the quotient by sheafifying the presheaf of quotient rings. -/
abbrev quotient := sheafify J A.raw

/-- The result satisfies descent for all covers of the site. -/
theorem isSheaf : Presheaf.IsSheaf J (A.quotient J) :=
  ((presheafToSheaf J _).obj A.raw).cond

/-- The canonical projection from the ambient ring. -/
def project : O ⟶ A.quotient J := A.reduce ≫ toSheafify J A.raw

/-- Every quotient section has local representatives in the ambient ring. -/
theorem locally_onto : Presheaf.IsLocallySurjective J (A.project J) where
  imageSieve_mem {U} s := by
    apply J.superset_covering _ (Presheaf.imageSieve_mem J (toSheafify J A.raw) s)
    rintro V f ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := A.reduce_onto _ z
    exact ⟨x,hz⟩

end Ideals

end SHIGURE.Conormal
