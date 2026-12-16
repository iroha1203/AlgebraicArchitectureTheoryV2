import Formal.SHIGURE.Part4.Ariadne.RecodeCover
import Formal.SHIGURE.Part4.Ariadne.ChangeInclusion
import Formal.SHIGURE.Part4.Ariadne.UnifyNatural

/-! # Reference changes in Theorem 11.7, step 3

## Implementation notes

Use the affine groupoid of Theorem 11.5 for an unrestricted shift of
reference lifts over the same core. Imposing a zero correction at the
new origin would change the prescribed operations on fixed or forbidden
edges. The common source for all comparisons is the original repair
groupoid, so the strict comparison laws also apply to a sequence mixing
reference changes and changes of cover.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {L : Layout K} {H : Frame K R} {S T : Set L.Candidate}

/-- Theorem 11.7 uses the strict inverse of Theorem 11.5 at every scope,
including shifts that move the reference on forbidden edges. -/
def reference (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1) :
    Coding (Repair H L S) (Anchored H L S a) where
  put := (anchoredEquivalence H L S a).functor
  get := (anchoredEquivalence H L S a).inverse
  put_get := anchored_forward_inverse (L := L) (H := H) (a := a) (S := S)
  get_put := anchored_inverse_forward (L := L) (H := H) (a := a) (S := S)

/-- Step 3 between two arbitrary references first adds the old shift
and then subtracts the new one. -/
theorem reference_shift (a a' : R.C1) (A : Anchored H L S a) :
    ((changeTo (reference H L S a) (reference H L S a')).obj A).h = A.h + a - a' :=
  congrArg (fun h : R.C1 => h - a') (anchored_inverse_coord H L S a A)

/-- Step 3 retains the entire translation label, even on automorphisms. -/
theorem reference_shift_label (a a' : R.C1) {A B : Anchored H L S a} (f : A ⟶ B) :
    ((changeTo (reference H L S a) (reference H L S a')).map f).b = f.b := by
  apply Subtype.ext
  rfl

open Assembly Fiber Piece Unify
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)] {J : Type l}
  (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U)) (a : R.C1)

/-- Step 3 subtracts the shift from every edge recovered by (11.8),
including the entries reconstructed from private coordinates. -/
theorem charts_reference_coord (t : Glue C S) :
    ((changeTo (charts C outside cover S) (reference H L S a)).obj t).h =
      ((recover C outside cover S).obj t).coord - a := rfl

/-- At each candidate name, step 3 translates the public entry of (11.9). -/
theorem charts_reference_candidate (t : Glue C S) (i : J) (d : L.Candidate)
    (hd : d.val ∈ (C i).U.edges) :
    ((changeTo (charts C outside cover S) (reference H L S a)).obj t).h d.val =
      (C i).value (t.point i) ⟨d.val, hd⟩ - a d.val := by
  rw [charts_reference_coord, Pi.sub_apply, recover_candidate C outside cover t i d hd]

/-- Conversely, reprojecting at the original reference restores the public
value by adding the shift at the same candidate name. The cover proof
supplies the inverse of (11.8), while projection alone is local. -/
theorem reference_charts_candidate (A : Anchored H L S a) (i : J) (d : L.Candidate)
    (hd : d.val ∈ (C i).U.edges) :
    (C i).value (((changeTo (reference H L S a) (charts C outside cover S)).obj A).point i)
        ⟨d.val, hd⟩ = A.h d.val + a d.val :=
  (candidate (C i) ((anchoredEquivalence H L S a).inverse.obj A) d hd).trans
    (congrFun (anchored_inverse_coord H L S a A) d.val)

/-- The strict restoration square of step 3 identifies the actual lifts
and operations computed in the shifted reference with those of (11.8). -/
theorem charts_reference_recovery (t : Glue C S) :
    let h := ((changeTo (charts C outside cover S) (reference H L S a)).obj t).h
    (R.rebase a).newLift h = ((recover C outside cover S).obj t).lift ∧
      (R.rebase a).adjusted h = ((recover C outside cover S).obj t).op := by
  let A := (changeTo (charts C outside cover S) (reference H L S a)).obj t
  have e : (anchoredEquivalence H L S a).inverse.obj A = (recover C outside cover S).obj t :=
    CategoryTheory.Functor.congr_obj (Recode.restore (charts C outside cover S) (reference H L S a)) t
  exact ⟨(anchored_lift H L S a A).symm.trans (congrArg Repair.lift e),
    (anchored_op H L S a A).symm.trans (congrArg Repair.op e)⟩

/-- The affine value in step 3 is forced by the original physical operation
on every fixed edge and every candidate forbidden at the chosen scope. -/
theorem charts_reference_constraints (t : Glue C S) :
    let h := ((changeTo (charts C outside cover S) (reference H L S a)).obj t).h
    (∀ e ∈ L.P.edges, h e = -a e) ∧ (∀ d : L.Candidate, d ∉ S → h d.val = -a d.val) := by
  intro h
  have he (e : Edge V) : h e = -a e ↔ ((recover C outside cover S).obj t).op e = R.base e := by
    rw [← R.rebase_fixed a h e, ← (charts_reference_recovery C outside cover a t).2]
  exact ⟨fun e m => (he e).mpr (((recover C outside cover S).obj t).fixed e m),
    fun d m => (he d.val).mpr (((recover C outside cover S).obj t).forbidden d m)⟩

/-- Each vertex label in step 3 agrees with the original local arrow
on every chart containing that vertex. -/
theorem charts_reference_label {t u : Glue C S} (f : t ⟶ u) (i : J) (x : (C i).U.vertices) :
    ((changeTo (charts C outside cover S) (reference H L S a)).map f).b.val x.val =
      (label (f.part i)).val x :=
  recover_label C outside cover f i x

/-- Step 3 commutes with relaxing prohibitions on the whole groupoid. -/
theorem charts_reference_natural (h : S ⊆ T) :
    widen C h ⋙ changeTo (charts C outside cover T) (reference H L T a) =
      changeTo (charts C outside cover S) (reference H L S a) ⋙ anchoredInclusion L H a h := by
  exact natural (charts C outside cover S) (reference H L S a)
    (charts C outside cover T) (reference H L T a)
    (widen C h) (repairInclusion L H h) (anchoredInclusion L H a h)
    (recover_natural C outside cover h) (anchored_natural L H a h)

end SHIGURE.Ariadne.Recode
