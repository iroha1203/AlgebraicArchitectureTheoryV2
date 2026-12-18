import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalQuotient
import Mathlib.Algebra.Category.Grp.Abelian

/-! # Underlying additive sheaves and maps of (12.6) -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  {X Y : Cᵒᵖ}
variable (J : GrothendieckTopology C)

/-- Forget multiplication while retaining actual sections and restrictions. -/
abbrev additive (O : Cᵒᵖ ⥤ CommRingCat.{t}) :=
  O ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab

/-- The underlying morphism of additive groups on every domain. -/
abbrev additiveMap {F G : Cᵒᵖ ⥤ CommRingCat.{t}} (f : F ⟶ G) :
    additive F ⟶ additive G :=
  Functor.whiskerRight f (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab)

/-- The same underlying sets satisfy the sheaf condition. -/
theorem additive_sheaf (F : Cᵒᵖ ⥤ CommRingCat.{max u v})
    (h : Presheaf.IsSheaf J F) : Presheaf.IsSheaf J (additive F ⋙ forget Ab) :=
  (Presheaf.isSheaf_iff_isSheaf_forget J F (forget CommRingCat)).mp h

end SHIGURE.Conormal
