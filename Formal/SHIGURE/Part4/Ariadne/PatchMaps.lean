import Formal.SHIGURE.Part4.Ariadne.PatchData

/-! # Gluing reidentifications in Theorem 11.6

## Implementation notes

Choose a piece separately at each vertex, including isolated vertices.
Agreement on overlaps lets us check each square in any piece containing
the edge, even if its endpoints were assigned to different pieces.
-/

noncomputable section
namespace SHIGURE.Ariadne.Patch
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {H : Frame K R} {L : Layout K} {J : Type o}

/-- Theorem 11.6, faithfulness. The cover detects all vertex components
of a global reidentification through the projections `projectHom`. -/
theorem hom_ext_of_project (U : J → Closed K) (c : Closed.Covers U)
    {A B : Repair H L Set.univ} {d e : A ⟶ B}
    (h : ∀ i, projectHom (U i) d = projectHom (U i) e) : d = e := by
  apply Reident.ext
  intro x
  obtain ⟨i, hx⟩ := c.vertices x
  exact congrArg (fun f : LocalRepair.ofGlobal A (U i) ⟶ LocalRepair.ofGlobal B (U i) =>
    f.app ⟨x, hx⟩) (h i)

/-- Theorem 11.6, full faithfulness on a closed cover at full permission.
For projections of global repairs the comparison condition on each overlap
is equality of the two local automorphisms at every shared vertex. -/
theorem existsUnique_projectHom (U : J → Closed K) (c : Closed.Covers U)
    {A B : Repair H L Set.univ}
    (f : ∀ i, LocalRepair.ofGlobal A (U i) ⟶ LocalRepair.ofGlobal B (U i))
    (hf : ∀ i j (x : ((U i).inter (U j)).vertices),
      (f i).app ⟨x.val, x.property.1⟩ = (f j).app ⟨x.val, x.property.2⟩) :
    ∃! d : A ⟶ B, ∀ i, projectHom (U i) d = f i := by
  let a : ∀ x, Vertical p (X x) := fun x =>
    (f (c.vertices x).choose).app ⟨x, (c.vertices x).choose_spec⟩
  have ha (i : J) (x : V) (hx : x ∈ (U i).vertices) : a x = (f i).app ⟨x, hx⟩ :=
    hf (c.vertices x).choose i ⟨x, (c.vertices x).choose_spec, hx⟩
  let d : Reident A B :=
    { app := a
      fixed := fun x hx =>
        (f (c.vertices x).choose).fixed ⟨x, (c.vertices x).choose_spec⟩ hx
      square := fun e => by
        obtain ⟨i, he⟩ := c.edges e
        obtain ⟨hs, ht⟩ := (U i).edge e he
        have h := (f i).square ⟨e, he⟩
        rw [LocalRepair.ofGlobal_op, LocalRepair.ofGlobal_op] at h
        rw [ha i _ ht, ha i _ hs]
        exact h }
  have hd (i : J) : projectHom (U i) d = f i :=
    LocalReident.ext fun x => ha i x.val x.property
  exact ⟨d, hd, fun _ he => hom_ext_of_project U c fun i => (he i).trans (hd i).symm⟩

end SHIGURE.Ariadne.Patch
