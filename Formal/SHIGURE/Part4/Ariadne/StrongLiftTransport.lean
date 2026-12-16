import Formal.SHIGURE.Part4.Ariadne.StrongLiftDifference
import Formal.SHIGURE.Part4.Ariadne.StrongLiftKernel

/-! # Actual transport of vertical automorphisms in (11.1)

## Implementation notes

First transport the whole vertical group, even when it is nonabelian.
This will also apply to the specified face comparisons. The transport on
the smaller kernel then uses the strong property for the first projection.
Neither construction assumes bijectivity of the resulting homomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B]
  {D : Type i} [Category.{j} D] {X Y Z : E}

namespace Strong
variable {F : E ⥤ B} {l : X ⟶ Y} (hl : Strong F l)

include hl in
/-- Transport exists uniquely by comparison with the edge preceded by
the specified automorphism. -/
theorem exists_transport (a : Vertical F X) :
    ∃! b : Vertical F Y, l ≫ arrow b = arrow a ≫ l := by
  exact difference hl (comp (iso F a.val) hl) (by rw [F.map_comp, map_arrow, Category.id_comp])

include hl in
/-- Cancellation for the action of vertical automorphisms. -/
theorem cancel_vertical {a b : Vertical F Y} (e : l ≫ arrow a = l ≫ arrow b) :
    a = b :=
  arrow_injective (cancel hl (by rw [map_arrow, map_arrow]) e)

/-- The strong lifting property makes transport a group homomorphism. -/
def transport : Vertical F X →* Vertical F Y where
  toFun a := (exists_transport hl a).choose
  map_one' := cancel_vertical hl (by
    rw [(exists_transport hl 1).choose_spec.left]
    change 𝟙 _ ≫ l = l ≫ 𝟙 _
    simp)
  map_mul' a b := cancel_vertical hl (by
    rw [(exists_transport hl (a * b)).choose_spec.left, arrow_mul, arrow_mul,
      ← Category.assoc l, (exists_transport hl b).choose_spec.left, Category.assoc (arrow b) l,
      (exists_transport hl a).choose_spec.left, Category.assoc])

/-- Equation (11.1) before specializing to the projection kernel. -/
theorem transport_spec (a : Vertical F X) : l ≫ arrow (transport hl a) = arrow a ≫ l :=
  (exists_transport hl a).choose_spec.left

/-- Transport in the projection kernel agrees with transport of the
included element over the composite. -/
theorem transport_inclusion {p : E ⥤ B} {q : B ⥤ D}
    (h : Strong (p ⋙ q) l) (hp : Strong q (p.map l)) (a : Vertical p X) :
    inclusion p q Y (transport (first h hp) a) =
      transport h (inclusion p q X a) := by
  apply cancel_vertical h
  rw [inclusion_arrow, transport_spec, transport_spec, inclusion_arrow]

end Strong
end SHIGURE.Ariadne
