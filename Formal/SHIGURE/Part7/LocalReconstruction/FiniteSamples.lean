import Formal.SHIGURE.Part7.LocalReconstruction.LensReconstruction
import Mathlib.Data.Fintype.EquivFin

/-! # Finite supports can omit a witness or a state (Construction 22.1 and Example 22.3)

## Implementation notes

The first test looks at actual entries on a single support of two total maps.
The second reads the graphs of invertible arrows of a product lens. Every
finite sample of states misses a change seen on the full reference fiber.
-/

namespace SHIGURE.Reconstruction.Samples

open CategoryTheory

/-- Two copies of this total map compose to the diagonal. -/
def turn : MapTable (fun _ : Unit => Bool) (fun _ => Bool) := MapTable.read fun _ => Bool.not

/-- Can one witness both factors of the entry from false to false inside this table? -/
def inside (F : Finset (GraphSlot (fun _ : Unit => Bool) (fun _ => Bool))) : Prop :=
  ∃ b, ∃ (h : ⟨(), false, b⟩ ∈ F) (k : ⟨(), b, false⟩ ∈ F),
    turn.tables.entry F _ h ∧ turn.tables.entry F _ k

/-- The composite is true at the tested slot. The singleton misses the middle
value, whereas enlarging the support by the two required slots suffices. -/
theorem middle :
    (turn.comp turn).graph () false false ∧
    ¬ inside {⟨(), false, false⟩} ∧
    inside {⟨(), false, true⟩, ⟨(), true, false⟩, ⟨(), false, false⟩} := by
  refine ⟨⟨true, rfl, rfl⟩, ?_, ⟨true, by simp, by simp, rfl, rfl⟩⟩
  rintro ⟨b, hb, _, h, _⟩
  have e : true = b := h
  subst b
  simp at hb

/-- An infinite reference fiber, with just two views. -/
abbrev lens := Lens.product Bool ℕ

/-- Swap two hidden values simultaneously at both views. -/
def exchange (a b : ℕ) : lens ≅ lens :=
  let f : lens ⟶ lens :=
    ⟨fun x => (x.1, Equiv.swap a b x.2), id, fun _ => rfl, fun _ _ => rfl⟩
  have e : f ≫ f = 𝟙 lens := Lens.hom_ext (fun x =>
    Prod.ext rfl (Equiv.swap_apply_self a b x.2)) (fun _ => rfl)
  ⟨f, f, e, e⟩

/-- Even the full images of finitely many sampled states and all views do
not detect every automorphism on the reference fiber of Example 22.3. -/
theorem missed_state (S : Finset (Bool × ℕ)) :
    ∃ f : lens ≅ lens, f.hom.view = id ∧
      (∀ x ∈ S, (LensTables.homEquiv _ _ f.hom).table.apply .source x = x) ∧
      ∃ c : lens.Complement false,
        (LensTables.homEquiv _ _ f.hom).table.apply .source c.val ≠ c.val := by
  let K := S.image Prod.snd
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset K
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a K)
  rw [Finset.mem_insert, not_or] at hb
  refine ⟨exchange a b, rfl, ?_, ⟨(false, a), rfl⟩, ?_⟩
  · intro x hx
    rw [(LensTables.map_components _).1]
    have h : x.2 ∈ K := Finset.mem_image_of_mem _ hx
    exact Prod.ext rfl (Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem h ha)
      (ne_of_mem_of_not_mem h hb.2))
  · rw [(LensTables.map_components _).1]
    intro he
    have k : Equiv.swap a b a = a := congrArg Prod.snd he
    exact hb.1 ((Equiv.swap_apply_left a b).symm.trans k)

end SHIGURE.Reconstruction.Samples
