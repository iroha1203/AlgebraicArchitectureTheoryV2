import Formal.SHIGURE.Part4.DeformationsObstructions.SquareLabel

/-! # Traversing the four original edge laws -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

variable {m : ℕ} [NeZero m]

/-- Read a global state at a vertex, without dropping the permutation. -/
def atVertex (p : graph.State (label m) Set.univ) (v : Fin 4) : rotations m :=
  p.val ⟨v,trivial⟩

omit [NeZero m] in
/-- Every directed edge imposes the original multiplicative law. -/
theorem along (p : graph.State (label m) Set.univ) (e : Fin 4) :
    atVertex p (e + 1) = turn (label m e) * atVertex p e :=
  p.property e trivial trivial trivial

/-- The first three edge operations are identities. -/
theorem unchanged (p : graph.State (label m) Set.univ) (e : Fin 4) (h : e ≠ 3) :
    atVertex p (e + 1) = atVertex p e := by
  have hz : turn (0 : ZMod m) = 1 := atZero_injective ((atZero_turn _).trans atZero_one.symm)
  rw [along,label,if_neg h,hz,one_mul]

/-- A full traversal would force one extra step on the initial state. -/
theorem around (p : graph.State (label m) Set.univ) :
    atVertex p 0 = turn (1 : ZMod m) * atVertex p 0 := by
  have h : atVertex p 3 = atVertex p 0 :=
    (unchanged p 2 (by decide)).trans ((unchanged p 1 (by decide)).trans
      (unchanged p 0 (by decide)))
  exact (along p 3).trans (congrArg (turn (1 : ZMod m) * ·) h)

/-- No global state exists for any modulus at least two. -/
theorem impossible (hm : 2 ≤ m) : ¬Nonempty (graph.State (label m) Set.univ) := by
  rintro ⟨p⟩
  have h : turn (1 : ZMod m) = 1 :=
    mul_right_cancel ((around p).symm.trans (one_mul _).symm)
  have hs : (turn (1 : ZMod m)).val = step m := by
    apply Equiv.ext
    intro z
    rw [apply_eq,atZero_turn]
    rfl
  exact step_ne_one hm (hs.symm.trans (congrArg Subtype.val h))

end SHIGURE.Rotation.Square
