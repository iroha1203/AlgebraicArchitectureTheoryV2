import Formal.SHIGURE.Part6.RepairObservation.Conservation.Filtration

/-! # Representatives for successive quotients in Theorem 21.17

## Implementation notes

Use the same source representative on both sides of a comparison.
This gives evaluation lemmas for quotient maps, including the two intermediate
quotients in the proof, without choosing a splitting of the filtration.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]
  (f : V →ₗ[k] A) (g : V →ₗ[k] B)
  (hf : Function.Surjective f) (hg : Function.Surjective g)
  (h : ∀ x, f x = 0 ↔ g x = 0)

/-- Compare two quotient presentations with the same zero representatives. -/
def compare (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) : A ≃ₗ[k] B :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq f.ker g.ker (Submodule.ext h)).trans
      (g.quotKerEquivOfSurjective hg))

/-- The comparison preserves the chosen representative. -/
theorem compare_apply (x : V) : compare f g hf hg h (f x) = g x := by
  unfold compare
  rw [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

variable (U G Z : Submodule k V)

/-- The image of a space in the frozen quotient is the space modulo
its intersection with the permission space. -/
def layerEquiv : (G ⧸ U.comap G.subtype) ≃ₗ[k] layer U G :=
  compare _ _ (U.comap G.subtype).mkQ_surjective (toLayer_onto U G) fun x => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Subtype.ext_iff]
    exact (Submodule.Quotient.mk_eq_zero U).symm

/-- A cochain maps to its class in the common ambient quotient. -/
theorem layerEquiv_apply (x : G) :
    layerEquiv U G ((U.comap G.subtype).mkQ x) = toLayer U G x :=
  compare_apply _ _ _ _ _ x

/-- The intermediate denominator in the cycle space. -/
abbrev killedCycles := G.comap Z.subtype ⊔ U.comap Z.subtype

/-- Because every change is a cycle, a cycle in the sum with U can be
written with the allowed summand itself a cycle. -/
theorem mem_killedCycles (le : G ≤ Z) (x : Z) :
    x ∈ killedCycles U G Z ↔ x.val ∈ G ⊔ U := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨y.val, hy, z.val, hz, rfl⟩
  · intro hx
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp hx
    have hz' : z ∈ Z := by
      exact (Z.add_mem_iff_right (le hy)).mp (e.symm ▸ x.property : y + z ∈ Z)
    exact Submodule.mem_sup.mpr ⟨⟨y, le hy⟩, hy, ⟨z, hz'⟩, hz, Subtype.ext e⟩

/-- The middle factor is the quotient of cycles by changes and permitted cycles. -/
def cycleEquiv (le : G ≤ Z) : (Z ⧸ killedCycles U G Z) ≃ₗ[k] middle U G Z :=
  compare _ _ (killedCycles U G Z).mkQ_surjective (toMiddle_onto U G Z) fun z => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, toMiddle_zero]
    exact mem_killedCycles U G Z le z

/-- The middle comparison reads the original cycle in the frozen quotient. -/
theorem cycleEquiv_apply (le : G ≤ Z) (z : Z) :
    cycleEquiv U G Z le ((killedCycles U G Z).mkQ z) = toMiddle U G Z z :=
  compare_apply _ _ _ _ _ z

end SHIGURE.Ariadne.Conservation
