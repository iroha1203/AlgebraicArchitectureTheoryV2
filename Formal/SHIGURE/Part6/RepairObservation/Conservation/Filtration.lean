import Mathlib.LinearAlgebra.Isomorphisms

/-! # The three-step filtration of frozen corrections, Theorem 21.17

## Implementation notes

The two submodules are images in the **same** quotient. Their inverse images
are the sums with the permission space. This works over a field and over ℤ,
so all subsequent comparisons count exactly the same factors in both cases.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable (U G Z : Submodule k V)

/-- The image of a space of corrections in the frozen coordinates. -/
abbrev layer (U W : Submodule k V) := W.map U.mkQ

/-- The inverse image of a layer is the sum with the allowed corrections. -/
theorem mem_layer (x : V) : U.mkQ x ∈ layer U G ↔ x ∈ G ⊔ U := by
  change x ∈ (G.map U.mkQ).comap U.mkQ ↔ _
  rw [Submodule.comap_map_mkQ, sup_comm]

/-- All four terms in the filtration, using the complex identity at the middle step. -/
theorem filtration (h : G ≤ Z) :
    (⊥ : Submodule k (V ⧸ U)) ≤ layer U G ∧
    layer U G ≤ layer U Z ∧ layer U Z ≤ ⊤ :=
  ⟨bot_le, Submodule.map_mono h, le_top⟩

/-- The first layer as a submodule of the second. -/
abbrev firstInSecond := (layer U G).comap (layer U Z).subtype

/-- The middle successive quotient of the filtration. -/
abbrev middle := (layer U Z) ⧸ firstInSecond U G Z

/-- The final successive quotient of the filtration. -/
abbrev last := (V ⧸ U) ⧸ layer U Z

/-- Projection onto the layer represented by the given submodule. -/
def toLayer (U W : Submodule k V) : W →ₗ[k] layer U W :=
  (U.mkQ.comp W.subtype).codRestrict _ fun x => ⟨x.val, x.property, rfl⟩

/-- The original cochain represents its image in the layer. -/
theorem toLayer_val (x : G) : (toLayer U G x).val = U.mkQ x.val := rfl

/-- Every layer element has a representative in the given submodule. -/
theorem toLayer_onto : Function.Surjective (toLayer U G) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Projection from cycles to the second successive quotient. -/
def toMiddle : Z →ₗ[k] middle U G Z :=
  (firstInSecond U G Z).mkQ.comp (toLayer U Z)

/-- Every element of the middle quotient is represented by a cycle. -/
theorem toMiddle_onto : Function.Surjective (toMiddle U G Z) :=
  (firstInSecond U G Z).mkQ_surjective.comp (toLayer_onto U Z)

/-- A cycle dies in the middle quotient just when it differs from a
change by a permitted correction. -/
theorem toMiddle_zero (z : Z) : toMiddle U G Z z = 0 ↔ z.val ∈ G ⊔ U :=
  (Submodule.Quotient.mk_eq_zero (firstInSecond U G Z)).trans (mem_layer U G z.val)

/-- Projection from all edge coordinates to the last successive quotient. -/
def toLast (U Z : Submodule k V) : V →ₗ[k] last U Z :=
  (layer U Z).mkQ.comp U.mkQ

/-- Every element of the last quotient has an edge representative. -/
theorem toLast_onto : Function.Surjective (toLast U Z) :=
  (layer U Z).mkQ_surjective.comp U.mkQ_surjective

/-- The last projection kills precisely the sum of cycles and allowed edges. -/
theorem toLast_zero (x : V) : toLast U Z x = 0 ↔ x ∈ Z ⊔ U :=
  (Submodule.Quotient.mk_eq_zero (layer U Z)).trans (mem_layer U Z x)

end SHIGURE.Ariadne.Conservation
