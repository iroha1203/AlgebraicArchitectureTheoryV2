import Formal.SHIGURE.Part4.Ariadne.ReferenceData

/-! # The additive projection kernel of Setting 11.1

## Implementation notes

Index the additive group by the selection so its commutativity witness
is available without a new global instance on arbitrary vertical groups.
The identification keeps the underlying automorphism unchanged.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Selection
variable (R : Selection p q X)

/-- Additive notation for the entire kernel at a vertex. -/
def A (_R : Selection p q X) (x : V) := Additive (Vertical p (X x))

/-- The commutative group structure uses just the assumption at this vertex. -/
instance additive (x : V) : AddCommGroup (R.A x) :=
  letI := R.comm x
  inferInstanceAs (AddCommGroup (Additive (Vertical p (X x))))

/-- The coordinates are precisely the vertical subgroup at the first projection. -/
def coordinates (x : V) : R.A x ≃+ Additive (Vertical p (X x)) :=
  { Equiv.refl _ with map_add' := fun _ _ => rfl }

/-- The element of the vertical subgroup represented by a coordinate. -/
def vertical (a : R.A x) : Vertical p (X x) := (R.coordinates x a).toMul

/-- The inclusion into the upper fiber automorphisms in (11.1). -/
def iota (a : R.A x) : Vertical (p ⋙ q) (X x) := inclusion p q _ (R.vertical a)

/-- Actual action of a coordinate at a vertex. -/
def act (a : R.A x) : X x ⟶ X x := arrow (R.iota a)

/-- Every kernel automorphism acts over the identity of the first projection. -/
theorem act_map (a : R.A x) : p.map (R.act a) = 𝟙 _ := map_arrow (R.vertical a)

/-- Zero acts by the identity. -/
theorem act_zero (x : V) : R.act (0 : R.A x) = 𝟙 _ := rfl

/-- The last summand to act is written first, as in (11.1). -/
theorem act_add (a b : R.A x) : R.act (a + b) = R.act b ≫ R.act a := rfl

/-- The inclusion distinguishes all kernel coordinates. -/
theorem act_injective : Function.Injective (R.act (x := x)) := by
  intro a b h
  have e : R.vertical a = R.vertical b := arrow_injective (F := p) h
  exact (R.coordinates x).injective (congrArg Additive.ofMul e)

/-- A fixed strong lift distinguishes the corrections at its target. -/
theorem cancel_act {l : X x ⟶ X y} (hl : Strong p l) {a b : R.A y}
    (h : l ≫ R.act a = l ≫ R.act b) : a = b :=
  R.act_injective (Strong.cancel hl (by rw [act_map, act_map]) h)

end Selection
end SHIGURE.Ariadne
