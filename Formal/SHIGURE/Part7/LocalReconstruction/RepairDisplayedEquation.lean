import Formal.SHIGURE.Part7.LocalReconstruction.RepairDisplayedGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeMoved

/-! # Reading Equation (22.7) from the two native presentations

## Implementation notes

The coordinate read in the displayed model contains both changes of
origin. Subtract the label differential on edges and undo both shifts
on a comparison. A vector satisfying the three conditions determines a
unique arrow between the given tables, even when its differential vanishes.
Full faithfulness at the two pullbacks gives the corresponding uniqueness
on the actual local solutions of Construction 8.8.
-/

noncomputable section

universe u v w t i j m n s r

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S : Set L.Candidate}

open ActionRule ActionData
attribute [local instance] ActionRule.output

variable {A B : Table.Marked H L S}

/-- Subtracting the recorded differential restores the original edge coordinates. -/
theorem shown_restore (A : Table.Marked H L S) :
    shown A - R.d0 A.tags.value = A.valid.solution.h.val := by
  rw [shown_eq, add_sub_cancel_right]

/-- Undo both recorded shifts on the actual native comparison. -/
theorem offset_restore (f : A ⟶ B) :
    offset f - B.tags.value + A.tags.value = f.raw.offset := by
  funext x
  rw [Pi.add_apply, Pi.sub_apply, offset_entry]
  exact Table.gamma_restore f x

/-- An arbitrary vertex vector gives exactly one comparison if and only if
the three equations of (22.7) hold for the two displayed graphs. -/
theorem displayed_comparison (A B : Table.Marked H L S) (b : R.C0) :
    (∃! f : A ⟶ B, offset f - B.tags.value + A.tags.value = b) ↔
      shown B - R.d0 B.tags.value = shown A - R.d0 A.tags.value + R.d0 b ∧
      (∀ x ∈ L.P.vertices, b x = 0) ∧
      (∀ e : L.Candidate, e ∉ S → R.d0 b e.val = 0) := by
  rw [shown_restore, shown_restore]
  constructor
  · rintro ⟨f, hf, _⟩
    rw [offset_restore] at hf
    subst b
    exact Table.translation_conditions f
  · rintro ⟨h, hp, he⟩
    have hd : R.d0 b ∈ L.C1 R S := by
      have hm := (L.C1 R S).sub_mem B.valid.solution.h.property A.valid.solution.h.property
      rwa [h, add_sub_cancel_left] at hm
    have hfix : b ∈ L.P.rel0 R := by
      change L.P.cut0 R b = 0
      exact funext fun x => hp x.val x.property
    have hb : b ∈ L.C0 R S :=
      (L.mem_C0 R S b).mpr ⟨hfix, (L.mem_C1 R S _).mpr ⟨((L.mem_C1 R S _).mp hd).1, he⟩⟩
    let g : A.valid.solution ⟶ B.valid.solution := ⟨⟨b, hb⟩, Subtype.ext h⟩
    let E := Table.solutionHomEquiv A B
    refine ⟨E.symm g, ?_, ?_⟩
    · exact (offset_restore (E.symm g)).trans
        (congrArg (fun a => a.b.val) (E.apply_symm_apply g))
    · intro f hf
      rw [offset_restore] at hf
      exact (E.eq_symm_apply).mpr (Translation.ext (Subtype.ext hf))

/-- Uniqueness passes through an equivalence of Hom types while retaining
the numerical coordinate selected by the predicate. -/
private theorem unique_through {X Y : Type*} (e : X ≃ Y) (P : Y → Prop) :
    (∃! x, P (e x)) ↔ ∃! y, P y := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨e x, hx, ?_⟩
    intro y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    exact congrArg e (h z hy)
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, hy, fun z hz => e.injective (h (e z) hz)⟩

/-- In the native marked and evaluated fibers, every vector of (22.7)
still determines a unique comparison retaining the two original labels. -/
theorem local_comparison (A B : Marked H L S) (b : R.C0) :
    (∃! f : A ⟶ B, offset f.fst.fst - B.fst.fst.tags.value + A.fst.fst.tags.value = b) ↔
      shown B.fst.fst - R.d0 B.fst.fst.tags.value =
        shown A.fst.fst - R.d0 A.fst.fst.tags.value + R.d0 b ∧
      (∀ x ∈ L.P.vertices, b x = 0) ∧
      (∀ e : L.Candidate, e ∉ S → R.d0 b e.val = 0) := by
  letI := project_isEquivalence H L S (J := R.A) (Equiv.refl R.C0)
  let E := (project H L S (J := R.A) (Equiv.refl R.C0)).asEquivalence.fullyFaithfulFunctor
  exact (unique_through (E.homEquiv (X := A) (Y := B))
    (fun f => offset f - B.fst.fst.tags.value + A.fst.fst.tags.value = b)).trans
      (displayed_comparison A.fst.fst B.fst.fst b)

end SHIGURE.Reconstruction.RepairRule.Native
