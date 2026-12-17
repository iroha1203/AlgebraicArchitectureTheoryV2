import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphCover
import Mathlib.Data.Fin.Basic

/-! # The directed four-cycle of Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- Four named vertices and four separately named edges. -/
def graph : Graph (Fin 4) (Fin 4) := ⟨id,fun i => i + 1⟩

/-- Each member consists of just one edge and its endpoints. -/
def U (i : Fin 4) : Set (Fin 4 ⊕ Fin 4)
  | .inl v => v = i ∨ v = i + 1
  | .inr e => e = i

/-- The two endpoints in a cover member. -/
theorem vertex_iff (v i : Fin 4) : Sum.inl v ∈ U i ↔ v = i ∨ v = i + 1 := Iff.rfl

/-- Exactly one named edge in each member. -/
theorem edge_iff (e i : Fin 4) : Sum.inr e ∈ U i ↔ e = i := Iff.rfl

/-- Each member is closed under taking endpoints. -/
theorem closed (i : Fin 4) : graph.Closed (U i) := by
  intro e he
  obtain rfl := (edge_iff e i).mp he
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- Every cell is covered, including the closing edge of the cycle. -/
theorem covers : ∀ z, ∃ i, z ∈ U i
  | .inl v => ⟨v,Or.inl rfl⟩
  | .inr e => ⟨e,rfl⟩

/-- The two endpoints are different even for the closing edge. -/
theorem different : ∀ i : Fin 4, i ≠ i + 1 := by decide

end SHIGURE.Rotation.Square
