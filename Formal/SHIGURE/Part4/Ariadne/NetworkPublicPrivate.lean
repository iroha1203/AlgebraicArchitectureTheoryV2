import Formal.SHIGURE.Part4.Ariadne.NetworkPublicBlocks

/-! # Vanishing private contribution in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R

/-- A private correction has zero value on every public coordinate. -/
theorem hidden_zero {i : Bool} (a : Hidden x y i) (n : Name) (hn : loop n ∈ (region i).edges)
    (hp : loop n ∈ Partition.publicEdges design (Partition.external region {i})) :
    localValue x y a.val n hn = 0 := by
  have eq := a.property ⟨loop n,hn⟩ (fun h =>
    Partition.exclusive design (Partition.external region {i}) _ h hp)
  exact (congrArg (label R R p) eq).trans (map_zero _)

/-- The shared always allowed edge is visible on both sides. -/
theorem seen_e (i : Bool) :
    loop .e ∈ Partition.publicEdges design (Partition.external region {i}) :=
  .inr ⟨(always _).mpr (.inl rfl), (outside_region i _).mpr rfl⟩

/-- In both regions the entire private subspace lies in the kernel. -/
theorem private_zero (i : Bool) (a : Hidden x y i) : (blocks x y i).D a = 0 := by
  change Space.d1 F (scalar R R) design.P (region i) (a.val + 0) = 0
  rw [add_zero]
  apply face_injective x y i
  have hz : faceValue x y (i := i) 0 = 0 := map_zero (label R R p)
  rw [hz]
  cases i
  · rw [left_d, hidden_zero x y a .e rfl (seen_e _),
      hidden_zero x y a .b rfl (.inl (.inl rfl)), add_zero]
  · rw [right_d, hidden_zero x y a .e rfl (seen_e _),
      hidden_zero x y a .b rfl (.inl (.inl rfl)),
      hidden_zero x y a .c rfl (.inl (.inr rfl)), sub_zero, add_zero]

/-- The obstruction test reduces to an equation with no private variables. -/
theorem seen_iff (i : Bool) (z : Seen x y i) :
    z ∈ Fiber.relation (blocks x y i) ↔
    Space.d1 F (scalar R R) design.P (region i) z.val = (blocks x y i).r := by
  rw [Fiber.mem_iff]
  have eq : (blocks x y i).F z = Space.d1 F (scalar R R) design.P (region i) z.val := by
    change Space.d1 F (scalar R R) design.P (region i) (0 + z.val) = _
    rw [zero_add]
  rw [eq, eq_comm (a := Space.d1 F (scalar R R) design.P (region i) z.val), ← sub_eq_zero]
  constructor
  · rintro ⟨a,ha⟩
    exact ha.symm.trans (private_zero x y i a)
  · exact fun h => ⟨0, (map_zero _).trans h.symm⟩

end SHIGURE.Ariadne.Network
