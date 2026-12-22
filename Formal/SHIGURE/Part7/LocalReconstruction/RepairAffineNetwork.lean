import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleComparison
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsEquivalence
import Formal.SHIGURE.Part4.Ariadne.NetworkRowsArrows
import Formal.SHIGURE.Part6.RepairObservation.Readings.Local

/-! # Returning to the finite affine network in Example 22.6

## Implementation notes

For an arbitrary affine network in Theorem 11.13 we read the actual
operations on the underlying affine spaces at every argument, in addition
to the regular action graphs. Then specialize to the network in Example
11.14 over the three-element field. The local public relations determine
the two equations, and the free parameter of the kernel line is retained
as part of each object. No representative is selected.
-/

noncomputable section

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne AffineTower Table

namespace Example

open Network

/-- The unmodified input has an accepted primitive table. The changed input has none
with the two candidates forbidden, even allowing a free internal correction. -/
theorem update :
    Nonempty (Strict (diagram true 0 0) design ∅) ∧
    ¬ Nonempty (Strict (diagram true 0 1) design ∅) := by
  constructor
  · exact ⟨(strictObjects (diagram true 0 0) design ∅).symm
      ((answers true 0 0 ∅).symm ⟨(0, 0, 0, 0), zero_test.1⟩)⟩
  · rintro ⟨A⟩
    obtain ⟨⟨u, h, z, w⟩, hz, hw, hu, hv⟩ :=
      answers true 0 1 ∅ (strictObjects (diagram true 0 1) design ∅ A)
    have h₁ : z = 0 := hz (fun e => e)
    have h₂ : w = 0 := hw (fun e => e)
    rw [h₁, add_zero] at hu
    change u - z + w = 1 at hv
    rw [hu, h₁, h₂, sub_zero, add_zero] at hv
    exact zero_ne_one hv

end Example

namespace Affine

universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
  (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  {D : Layout K} {S : Set D.Candidate}

/-- Read the actual operation on every element of the affine space, with its edge label. -/
def graph (P : Strict (frame L R K c align) D S) :
    MapTable (fun _ : Edge V => A) (fun _ => A) :=
  MapTable.read fun e x =>
    (show A ≃ᵃ[k] A from (strictObjects (frame L R K c align) D S P).op e) x

/-- The actual graph recovers the full affine formula on every input of every edge.
The correction is the label of the regular action at zero. -/
theorem graph_apply (P : Strict (frame L R K c align) D S) (e : Edge V) (x : A) :
    (graph L R K c align P).apply e x =
      (R e).linear x + R e 0 + label L R e.2.1 (P.ops.apply e 0) := by
  unfold graph
  rw [MapTable.apply_read]
  exact adjusted_apply L R P.valid.solution.h.val e x

/-- Evaluation at zero recovers the full correction, including every hidden coordinate. -/
theorem graph_zero (P : Strict (frame L R K c align) D S) (e : Edge V) :
    (graph L R K c align P).apply e 0 - R e 0 = label L R e.2.1 (P.ops.apply e 0) := by
  rw [graph_apply, map_zero (R e).linear, zero_add, add_sub_cancel_left]

/-- Distinct repairs are separated by the primitive graphs of the affine operations. -/
theorem graph_injective :
    Function.Injective (graph L R K c align (D := D) (S := S)) := by
  intro P Q h
  apply (strictObjects (frame L R K c align) D S).injective
  apply Repair.ext
  funext e
  apply AffineEquiv.ext
  intro x
  have he := congrArg (fun g : MapTable (fun _ : Edge V => A) (fun _ => A) => g.apply e x) h
  simpa only [graph, MapTable.apply_read] using he

end Affine

namespace Example

open Network

/-- The original reflected network as well as the structural change of Example 11.14. -/
abbrev OriginalTable (reflect : Bool) (x y : F) (S : Set design.Candidate) :=
  Strict (diagram reflect x y) design S

variable (r : Bool) (x y : F) (S : Set design.Candidate)

/-- Every input and every permission set recover exactly the four-coordinate answers. -/
def rows : OriginalTable r x y S ≃ Answers r x y S :=
  (strictObjects (diagram r x y) design S).trans (answers r x y S)

/-- On each of the six edges the recovered value uses precisely its coordinate from the row. -/
theorem row_apply (P : OriginalTable r x y S) (d : Edge (Quiver.SingleObj Name)) (t : F) :
    let q := (rows r x y S P).val
    (show F ≃ᵃ[F] F from (strictObjects (diagram r x y) design S P).op d) t =
      (ops r x y d).linear t + ops r x y d 0 + values q.1 q.2.1 q.2.2.1 q.2.2.2 d := by
  intro q
  have h := restore r x y S (rows r x y S P) d t
  have e : (answers r x y S).symm (rows r x y S P) =
      strictObjects (diagram r x y) design S P := (answers r x y S).symm_apply_apply _
  rw [e] at h
  rw [h]
  change values q.1 q.2.1 q.2.2.1 q.2.2.2 d + ops r x y d t = _
  rw [add_comm, evaluate (ops r x y d) t]

/-- With the old vertex fixed, every hom set is exactly the equality test on rows. -/
def rowHoms (P Q : OriginalTable r x y S) :
    (P ⟶ Q) ≃ PLift ((rows r x y S P).val = (rows r x y S Q).val) :=
  let e := physicalHoms (diagram r x y) design S P Q
  { toFun f := ⟨congrArg (fun a => (answers r x y S a).val)
      ((nonempty_hom_iff_eq r x y S _ _).mp ⟨e f⟩)⟩
    invFun h := eqToHom ((rows r x y S).injective (Subtype.ext h.down))
    left_inv f := e.injective ((hom_subsingleton r x y S _ _).allEq _ (e f))
    right_inv _ := Subsingleton.elim _ _ }

/-- The two simultaneous face laws are exactly equation (21.8) with the same `u,z` on
both faces. All choices of the correction on the repeated reflection are retained. -/
theorem all_rows (u h z w : F) :
    (∃! P : OriginalTable true x y Set.univ,
      (rows true x y Set.univ P).val = (u, h, z, w)) ↔ u + z = x ∧ u - z + w = y := by
  rw [← Readings.simultaneous x y u h z w]
  let e := rows true x y Set.univ
  constructor
  · rintro ⟨P, hp, _⟩
    exact hp ▸ (e P).property
  · intro ha
    let q : Answers true x y Set.univ := ⟨(u,h,z,w), ha⟩
    refine ⟨e.symm q, congrArg Subtype.val (e.apply_symm_apply q), ?_⟩
    exact fun P hp => e.injective ((show e P = q from Subtype.ext hp).trans
      (e.apply_symm_apply q).symm)

/-- The primitive words at every state give those same two relations on a common row. -/
theorem row_words (u h z w : F) :
    let L := corrected true x y u h z w
    (∃! P : OriginalTable true x y Set.univ, (rows true x y Set.univ P).val = (u, h, z, w)) ↔
      (∀ t, word L (cells.left false) t = word L (cells.right false) t) ∧
      (∀ t, word L (cells.left true) t = word L (cells.right true) t) := by
  intro L
  exact (all_rows x y u h z w).trans
    (and_congr (Readings.local_equations x y u h z w).1
      (Readings.local_equations x y u h z w).2).symm

/-- The public coordinate records both candidates and the shared always permitted edge. -/
abbrev PublicRow := {q : F × F × F //
    (b ∉ S → q.2.1 = 0) ∧ (c ∉ S → q.2.2 = 0) ∧
    q.1 + q.2.1 = x ∧ q.1 - q.2.1 + q.2.2 = y}

/-- Every accepted public row has a full copy of the internal scalar, with no identified
values. Restrictions on either candidate are retained. -/
def separate :
    OriginalTable true x y S ≃ PublicRow x y S × F :=
  (rows true x y S).trans {
    toFun q := (⟨(q.val.1, q.val.2.2), q.property⟩, q.val.2.1)
    invFun p := ⟨(p.1.val.1, p.2, p.1.val.2), p.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

/-- Changing only the internal coordinate preserves the public readings and cannot be
realized by any comparison of the original fixed-vertex network. -/
theorem hidden_distinguished (q : PublicRow x y S) {h h' : F} (e : h ≠ h') :
    ¬ Nonempty ((separate x y S).symm (q, h) ⟶ (separate x y S).symm (q, h')) := by
  rintro ⟨f⟩
  have hz := (rowHoms true x y S _ _ f).down
  have hp := (rows true x y S).injective (Subtype.ext hz)
  exact e (congrArg Prod.snd ((separate x y S).symm.injective hp))

end Example

end SHIGURE.Reconstruction.RepairRule
