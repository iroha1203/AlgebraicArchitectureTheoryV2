import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphCover

/-! # Uniform values on connected closed regions in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

variable {G : Graph V E} {A : Set (V ⊕ E)} {c : E → ZMod m}

/-- Being constant is a condition on pairs, so the empty family is uniform. -/
def Uniform {B : Type w} (f : Point A → B) : Prop := ∀ i j, f i = f j

/-- To check uniformity on a connected subgraph it suffices to compare
the two endpoints of each retained edge. -/
theorem uniform_of_edges {B : Type w} (h : G.Closed A) (k : G.Connected A)
    (f : Point A → B) (e : ∀ d : E, ∀ hd : Sum.inr d ∈ A,
      f ⟨G.src d,(h d hd).1⟩ = f ⟨G.dst d,(h d hd).2⟩) : Uniform f := by
  classical
  intro i j
  let g : V → B := fun v => if hv : Sum.inl v ∈ A then f ⟨v,hv⟩ else f i
  have p : ∀ d : E, Sum.inr d ∈ A → g (G.src d) = g (G.dst d) := by
    intro d hd
    dsimp only [g]
    rw [dif_pos (h d hd).1, dif_pos (h d hd).2]
    exact e d hd
  have t := propagate g p (k i.val j.val i.property j.property)
  dsimp only [g] at t
  rwa [dif_pos i.property,dif_pos j.property] at t

/-- Empty intersections need no connectivity test. -/
theorem Cover.all_connected {U : I → Set (V ⊕ E)} (H : G.Cover U) (B : Cech.Region U) :
    G.Connected B.val :=
  fun x y hx hy => H.connected B ⟨_,hx⟩ x y hx hy

end Graph
end SHIGURE.Rotation
