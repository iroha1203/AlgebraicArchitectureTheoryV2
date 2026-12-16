import Formal.SHIGURE.Part4.Ariadne.RegionalData

/-! # Reidentifications on intermediate regions in Theorem 11.7

## Implementation notes

Choose a child for each vertex of the parent, including isolated vertices.
For each edge, agreement at its endpoints lets us use the square in a
single child containing that edge. Only edges of the parent enter the proof.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regional
open CategoryTheory Quiver Piece
universe l u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P W : Closed K} {H : Frame K R} {J : Type l}
  (U : J → Closed K) (c : Closed.union U = W)

/-- Theorem 11.7, step 4. The restrictions along a closed cover of the
parent determine every component of a local reidentification. -/
theorem hom_ext_of_restrict {A B : LocalRepair H P W} {d e : A ⟶ B}
    (h : ∀ i, Patch.restrictHom (inside U c i) d = Patch.restrictHom (inside U c i) e) :
    d = e := by
  apply LocalReident.ext
  intro x
  obtain ⟨i, hx⟩ := vertex U c x
  exact congrFun (congrArg LocalReident.app (h i)) ⟨x.val, hx⟩

/-- Theorem 11.7, step 4. Strict matching on shared vertices gives a
unique reidentification between the actual repairs on the parent. -/
theorem existsUnique_restrictHom {A B : LocalRepair H P W}
    (f : ∀ i, A.restrict (inside U c i) ⟶ B.restrict (inside U c i))
    (hf : ∀ i j (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices),
      (f i).app ⟨x, hi⟩ = (f j).app ⟨x, hj⟩) :
    ∃! d : A ⟶ B, ∀ i, Patch.restrictHom (inside U c i) d = f i := by
  let a : ∀ x : W.vertices, Vertical p (X x.val) := fun x =>
    (f (vertex U c x).choose).app ⟨x.val, (vertex U c x).choose_spec⟩
  have ha (i : J) (x : W.vertices) (hx : x.val ∈ (U i).vertices) :
      a x = (f i).app ⟨x.val, hx⟩ :=
    hf (vertex U c x).choose i x.val (vertex U c x).choose_spec hx
  let d : LocalReident A B :=
    { app := a
      fixed := fun x hx =>
        (f (vertex U c x).choose).fixed ⟨x.val, (vertex U c x).choose_spec⟩ hx
      square := fun e => by
        obtain ⟨i, he⟩ := edge U c e
        obtain ⟨hs, ht⟩ := (U i).edge e.val he
        have h := (f i).square ⟨e.val, he⟩
        rw [A.restrict_op, B.restrict_op] at h
        rw [ha i (W.dst e) ht, ha i (W.src e) hs]
        exact h }
  have hd (i : J) : Patch.restrictHom (inside U c i) d = f i :=
    LocalReident.ext fun x => ha i ⟨x.val, (inside U c i).1 x.property⟩ x.property
  exact ⟨d, hd, fun _ he => hom_ext_of_restrict U c fun i => (he i).trans (hd i).symm⟩

end SHIGURE.Ariadne.Regional
