import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateRestriction

/-! # Local states on trees, including empty restrictions in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ} [NeZero m]
namespace Graph

open Cech
variable (G : Graph V E) (c : E → ZMod m)

/-- The unique state on the empty region is the empty family. -/
def emptyState : Unique (G.State c ∅) where
  default := ⟨fun _ => 1,fun _ h => h.elim⟩
  uniq _ := Subtype.ext (funext fun v => v.property.elim)

/-- The empty equation family is the only lift on an empty intersection. -/
def emptyLift : Unique (G.Lift c ∅) where
  default := ⟨fun _ => 0,fun _ h => h.elim⟩
  uniq _ := Subtype.ext (funext fun v => v.property.elim)

variable [Finite E] {A : Set (V ⊕ E)}

/-- A tree supports an actual state with any chosen vertex as root. -/
def rooted (t : G.Tree A) (r : Point A) : G.State c A :=
  ⟨fun x => G.repair A c r.val x.val,fun _ he _ _ => G.forward A c t r.val he⟩

/-- Evaluation computes the root-normalized solution at every retained vertex. -/
theorem rooted_value (t : G.Tree A) (r x : Point A) :
    (G.evaluateState c A (G.rooted c t r)).val x = G.potential A c r.val x.val :=
  G.evaluate_repair _ _ _ _

variable [LinearOrder I] {U : I → Set (V ⊕ E)}

/-- The actual local states required by Theorem 12.6. -/
def choice (H : G.Cover U) (z : Simplex I 0) : G.State c (overlap U z).val :=
  G.rooted c (H.member z) ⟨_,(H.member z).1.choose_spec⟩

/-- The associated equation lifts on each member. -/
def chosenLift (H : G.Cover U) (z : Simplex I 0) : G.Lift c (overlap U z).val :=
  G.evaluateState c _ (G.choice c H z)

end Graph
end SHIGURE.Rotation
