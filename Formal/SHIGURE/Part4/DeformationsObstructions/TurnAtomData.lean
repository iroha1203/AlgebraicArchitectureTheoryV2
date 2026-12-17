import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformData
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.CategoryTheory.Types.Basic

/-! # The supported atoms of the cyclic family in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}

/-- The identity, product and inverse of uniform families are uniform.
The operations are the original permutations, before reading any integer. -/
def atoms (m : ℕ) (A : Set (V ⊕ E)) : Subgroup (Point A → rotations m) where
  carrier := {s | Uniform s}
  one_mem' _ _ := rfl
  mul_mem' hs ht i j := congrArg₂ (· * ·) (hs i j) (ht i j)
  inv_mem' hs i j := congrArg Inv.inv (hs i j)

/-- Every supported atom on a nonempty region is determined by one vertex. -/
theorem atom_ext (s t : atoms m A) (i : Point A) (h : s.val i = t.val i) : s = t :=
  Subtype.ext (funext fun j => (s.property j i).trans (h.trans (t.property i j)))

/-- Place the same permutation on every vertex of the region. -/
def repeatOp (A : Set (V ⊕ E)) : rotations m →* atoms m A where
  toFun b := ⟨fun _ => b, fun _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On the empty graph only the identity operation exists. -/
theorem empty_atom (s : atoms m (∅ : Set (V ⊕ E))) : s = 1 :=
  Subtype.ext (funext fun v => v.property.elim)

/-- Restriction of an atom forgets exactly the missing components. -/
def cutAtom (h : A ⊆ B) : atoms m B →* atoms m A where
  toFun s := ⟨fun v => s.val ⟨v.val,h v.property⟩,fun _ _ => s.property _ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The atom presheaf on all intersections. -/
def supported (m : ℕ) (U : I → Set (V ⊕ E)) : (Region U)ᵒᵖ ⥤ Type u where
  obj X := atoms m X.unop.val
  map f := ↾(cutAtom (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

end Graph
end SHIGURE.Rotation
