import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingKernel

/-! # Identifying the generated quotient by pointwise reduction -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable (m : ℕ) [NeZero m] (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)

/-- The independently generated quotient consists of uniform residues. -/
def residues : (equations m U).Ring X ≃+* scalars (ZMod m) X.unop.val :=
  (Ideal.quotEquivOfEq (ideal_kernel m U X)).trans
    (RingHom.quotientKerEquivOfSurjective reduce_onto)

/-- The distinguished quotient projection reduces the input pointwise. -/
theorem residues_mk (f : scalars ℤ X.unop.val) :
    residues m U X (Ideal.Quotient.mk ((equations m U).ideal X) f) =
      reduce m X.unop.val f := rfl

/-- For a closed nonempty intersection the quotient is the actual ring
of residues, identified by evaluating at any retained vertex. -/
def modAt {G : Graph V E} (H : G.Cover U) (h : X.unop.val.Nonempty) :
    (equations m U).Ring X ≃+* ZMod m :=
  (residues m U X).trans (scalarAt ⟨_,(vertex (H.region X.unop) h).choose_spec⟩)

/-- The ring on an empty intersection is the zero ring. -/
theorem empty_ring (h : X.unop.val = ∅) : Subsingleton ((equations m U).Ring X) := by
  haveI : Subsingleton (scalars (ZMod m) X.unop.val) := by rw [h]; exact empty_scalars _
  exact (residues m U X).injective.subsingleton

end Graph
end SHIGURE.Rotation
