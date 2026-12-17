import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingData

/-! # Reduction of the integer readings at every vertex -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

variable {A : Set (V ⊕ E)}

/-- Pointwise reduction from uniform integers to uniform residues. -/
def reduce (m : ℕ) (A : Set (V ⊕ E)) : scalars ℤ A →+* scalars (ZMod m) A where
  toFun f := ⟨fun v => (f.val v : ZMod m),fun i j => congrArg Int.cast (f.property i j)⟩
  map_one' := Subtype.ext (funext fun _ => Int.cast_one)
  map_zero' := Subtype.ext (funext fun _ => Int.cast_zero)
  map_add' f g := Subtype.ext (funext fun i => Int.cast_add (f.val i) (g.val i))
  map_mul' f g := Subtype.ext (funext fun i => Int.cast_mul (f.val i) (g.val i))

/-- Component computation on an arbitrary integer reading. -/
theorem reduce_apply (f : scalars ℤ A) (v : Point A) :
    (reduce m A f).val v = (f.val v : ZMod m) := rfl

/-- Reduction is onto even if the set of vertices is empty. -/
theorem reduce_onto [NeZero m] : Function.Surjective (reduce m A) := by
  intro y
  refine ⟨⟨fun v => ((y.val v).val : ℤ),fun i j =>
    congrArg (fun r : ZMod m => (r.val : ℤ)) (y.property i j)⟩,?_⟩
  apply Subtype.ext
  funext v
  rw [reduce_apply]
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (y.val v))

end Graph
end SHIGURE.Rotation
