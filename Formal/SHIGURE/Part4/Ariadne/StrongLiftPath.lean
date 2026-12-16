import Formal.SHIGURE.Part4.Ariadne.StrongLiftTransport

/-! # Identity and concatenation of transports in Setting 11.1 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B]
  {D : Type i} [Category.{j} D] {X Y Z : E}

namespace Strong
variable {F : E ⥤ B} {l : X ⟶ Y} {k : Y ⟶ Z}

/-- The empty path transports every automorphism to itself. -/
theorem transport_id (a : Vertical F X) :
    transport (iso F (Iso.refl X)) a = a := by
  apply cancel_vertical (iso F (Iso.refl X))
  rw [transport_spec]
  simp

/-- Equation (11.1) is compatible with concatenation in travel order. -/
theorem transport_comp (hl : Strong F l) (hk : Strong F k) (a : Vertical F X) :
    transport (comp hl hk) a = transport hk (transport hl a) := by
  apply cancel_vertical (comp hl hk)
  rw [transport_spec, Category.assoc l, transport_spec,
    ← Category.assoc l, transport_spec, Category.assoc]

end Strong
end SHIGURE.Ariadne
