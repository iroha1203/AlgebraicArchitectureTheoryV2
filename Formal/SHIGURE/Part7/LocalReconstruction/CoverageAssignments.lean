import Formal.SHIGURE.Part7.LocalReconstruction.CoverageLaws

/-! # Independence of unused slot names in Proposition 19.14

A family of reports may determine every item while leaving some of
the Chapter 18 names unspecified. Read the item values across all
the remaining assignments. A compatible assignment is used to test
references, with no global choice of an answer for each individual name.

## Implementation notes

The answer at an item can be unique even if the assignments witnessing
it are different. First compare the resolved values of the same occurrence.
The structural reconstruction then yields a unique underlying model.
Requiring a unique world across all assignments would additionally impose
uniqueness of slots that may occur in none of the presentations.
-/

noncomputable section

universe u w

namespace SHIGURE.Reconstruction.Coverage

open Observation

variable {I : Type w} {σ : Signature.{u}} {F : Frame σ}

/-- Retain every specified assignment as a separate copy of each source.
The records in these copies are the original Chapter 18 entries. -/
def alternatives (P : I → Observation.Presentation F) (Z : Set (Names F)) :
    Reports (Z × I) (Item.Answer (F := F)) :=
  fun i => reports P i.1.val i.2

variable {P : I → Observation.Presentation F} {Z : Set (Names F)}

/-- Any permitted assignment resolves precisely the common reported values.
No structural condition or nonempty completion fiber is needed here. -/
theorem alternatives_iff (h : Agree (alternatives P Z)) {z : Names F} (hz : z ∈ Z)
    (k : Item F) (x : k.Answer) :
    Seen (alternatives P Z) k x ↔ Seen (reports P z) k x := by
  constructor
  · rintro ⟨⟨w,i⟩,s,hs,he⟩
    have eq := h (w,i) (⟨z,hz⟩,i) k x (resolve z s) ⟨s,hs,he⟩ ⟨s,hs,rfl⟩
    exact ⟨i,s,hs,eq.symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨(⟨z,hz⟩,i),hi⟩

/-- The reference test describes exactly which assignments yield worlds
in the intersection of the original completion fibers. -/
theorem alternatives_completion (h : Full (alternatives P Z)) (g : Structural (alternatives P Z))
    (a : World F) (hz : a.slot ∈ Z) :
    a ∈ (union P).Comp ↔
      (∀ i, h.world g a.slot ∈ (P i).background) ∧ a = h.world g a.slot := by
  constructor
  · intro m
    obtain ⟨hb,hr⟩ := (union_iff P a).mp m
    have ha : Realizes (alternatives P Z) a :=
      fun k x e => hr k x ((alternatives_iff h.agree hz k x).mp e)
    have ea : a = h.world g a.slot := World.ext
      ((h.unique_structure g ha).trans (h.model g a.slot).symm) (h.slot g a.slot).symm
    exact ⟨fun i => (congrArg (· ∈ (P i).background) ea).mp (hb i),ea⟩
  · rintro ⟨hb,eq⟩
    rw [eq]
    refine (union_iff P _).mpr ⟨hb,?_⟩
    rw [h.slot]
    exact fun k x e => h.realizes g _ k x ((alternatives_iff h.agree hz k x).mpr e)

/-- All compatible worlds, with every unused slot choice preserved, are
reconstructed by testing the references on the assembled structure. -/
def assignmentEquiv (h : Full (alternatives P Z)) (g : Structural (alternatives P Z)) :
    {a : World F // a.slot ∈ Z ∧ a ∈ (union P).Comp} ≃
      {z : Z // ∀ i, h.world g z.val ∈ (P i).background} where
  toFun a := ⟨⟨a.val.slot,a.property.1⟩,
    ((alternatives_completion h g _ a.property.1).mp a.property.2).1⟩
  invFun z := ⟨h.world g z.val.val,by
    refine ⟨(h.slot g _).symm ▸ z.val.property,(union_iff P _).mpr ⟨z.property,?_⟩⟩
    rw [h.slot]
    exact fun k x e => h.realizes g _ k x ((alternatives_iff h.agree z.val.property k x).mpr e)⟩
  left_inv a := Subtype.ext ((alternatives_completion h g _ a.property.1).mp a.property.2).2.symm
  right_inv z := Subtype.ext (Subtype.ext (h.slot g _))

variable {T : Theory.{u}} {R : Frame T.signature}
  (P : I → Observation.Presentation R) (Z : Set (Names R))
  (h : Full (alternatives P Z)) (g : Structural (alternatives P Z))

/-- The common finite restrictions use the same primitive table before
choosing an assignment to check references. -/
def commonTables (laws : ∀ n, checks (alternatives P Z) (T.law n)) : LocalModel T :=
  ⟨R.carrier,h.primitive,h.valid g,fun n => (h.checks_iff g _).mp (laws n)⟩

/-- Proposition 19.14 with several possible assignments of names. The
underlying model is unique and reads back to exactly the common tables.
Only the reference check needs an assignment, and Laws remain separate. -/
theorem unique_across_assignments
    (references : ∃ z : Z, ∀ i, h.world g z.val ∈ (P i).background)
    (laws : ∀ n, checks (alternatives P Z) (T.law n)) :
    let L := commonTables P Z h g laws
    (∃! A : Model T, LocalModel.read A = L) ∧
      (∃! A : Model T, ∃ a : World R, a.slot ∈ Z ∧ a ∈ (union P).Comp ∧ a.model = A.obj) := by
  let L := commonTables P Z h g laws
  obtain ⟨z,hz⟩ := references
  refine ⟨LocalModel.unique_model _,L.assemble,?_,?_⟩
  · let a := (assignmentEquiv h g).symm ⟨z,hz⟩
    exact ⟨a.val,a.property.1,a.property.2,h.model g z.val⟩
  · rintro A ⟨a,ha,m,he⟩
    apply CategoryTheory.ObjectProperty.FullSubcategory.ext
    have eq := ((alternatives_completion h g _ ha).mp m).2
    exact he.symm.trans ((congrArg World.model eq).trans (h.model g _))

end SHIGURE.Reconstruction.Coverage
