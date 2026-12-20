import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourTest
import Formal.SHIGURE.Part4.Ariadne.NetworkCountTable

/-! # Native class counts for every input of Example 11.14

## Implementation notes

Each degree-zero cochain vanishes. Regardless of whether the current
input is soluble, the actual cycles at that input are in bijection
with the homogeneous answer tuples. This makes the counts independent
of the input translations without assuming an available repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Four
open Quiver AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "𝓡" => selection T T
local notation "lin" => scalar T T
variable (S : Set design.Candidate)

/-- Fixing the only vertex leaves a trivial reidentification space. -/
theorem fixed_vertex : Subsingleton (design.C0 𝓡 S) := by
  constructor
  intro a b
  apply Subtype.ext
  funext i
  have e : a.val i = 0 := congrFun (show design.P.cut0 𝓡 a.val = 0 from a.property.1) ⟨i, trivial⟩
  have f : b.val i = 0 := congrFun (show design.P.cut0 𝓡 b.val = 0 from b.property.1) ⟨i, trivial⟩
  exact e.trans f.symm

/-- No two distinct cycles can be related by a change of labels. -/
theorem class_injective : Function.Injective (design.class1 S (diagram true x y)) := by
  letI := fixed_vertex x y S
  apply (injective_iff_map_eq_zero _).mpr
  intro h eh
  obtain ⟨a, ha⟩ := (design.class1_zero_iff S (diagram true x y) h).mp eh
  rw [Subsingleton.elim a 0, map_zero] at ha
  exact Subtype.ext ha.symm

/-- The kernel is read by the homogeneous tuple tests, even at an insoluble input. -/
def cycleRead (z : design.Z1 𝓡 S) : Answers true 0 0 S :=
  ⟨read x y S z.val, (pass_zero_iff S _).mpr
    ⟨(support x y S z.val).1, (support x y S z.val).2, (closed_iff x y S z.val).mp z.property⟩⟩

/-- Every homogeneous tuple occurs as the actual coordinates of a unique cycle. -/
theorem cycleRead_bijective : Function.Bijective (cycleRead x y S) := by
  constructor
  · intro a b e
    exact Subtype.ext (read_injective x y S (congrArg Subtype.val e))
  · rintro ⟨q, h⟩
    obtain ⟨hb, hc, he⟩ := (pass_zero_iff S _).mp h
    obtain ⟨a, ha⟩ := read_lift x y S q hb hc
    have hz : design.d1 𝓡 S a = 0 := (closed_iff x y S a).mpr (ha.symm ▸ he)
    exact ⟨⟨a, hz⟩, Subtype.ext ha⟩

/-- The native H¹ group has the order of the original zero-input repair set. -/
theorem class_card :
    Nat.card (design.H1 S (diagram true x y)) = Nat.card (Repairs true 0 0 S) := by
  have onto := Cohomology.onto (design.d0 𝓡 S) (design.d1 𝓡 S) (design.d1_d0 S (diagram true x y))
  let e := Equiv.ofBijective (design.class1 S (diagram true x y))
    ⟨class_injective x y S, onto⟩
  exact Nat.card_congr (e.symm.trans ((Equiv.ofBijective _ (cycleRead_bijective x y S)).trans
    (answers true 0 0 S).symm))

end SHIGURE.Ariadne.Conservation.Four
