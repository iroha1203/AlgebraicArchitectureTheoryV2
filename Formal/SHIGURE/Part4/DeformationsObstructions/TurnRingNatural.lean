import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingQuotient

/-! # Reading a generated class on an actual subregion -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable (m : ℕ) [NeZero m] (U : I → Set (V ⊕ E)) {X Y : (Region U)ᵒᵖ}

/-- Restricting the actual quotient corresponds to forgetting residue components. -/
theorem residues_cut (f : X ⟶ Y) (x : (equations m U).Ring X) :
    residues m U Y ((equations m U).cut f x) =
      cutScalar (leOfHom f.unop) (residues m U X x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Saga.Equations.cut_mk,residues_mk,residues_mk]
  rfl

/-- The actual reading of an integer family is its pointwise residue. -/
theorem residues_read (a : scalars ℤ X.unop.val) (v : Point X.unop.val) :
    (residues m U X ((equations m U).residual X a () ())).val v =
      (a.val v : ZMod m) := rfl

/-- A nonempty graph reads the same scalar under every restriction that
has a vertex left to evaluate. -/
theorem residues_constant (f : X ⟶ Y) (x : (equations m U).Ring X)
    (v : Point Y.unop.val) (w : Point X.unop.val) :
    (residues m U Y ((equations m U).cut f x)).val v = (residues m U X x).val w := by
  rw [residues_cut]
  exact cut_scalarAt (leOfHom f.unop) v w _

end Graph
end SHIGURE.Rotation
