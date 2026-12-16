import Formal.SHIGURE.Part4.Ariadne.VisibleData
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # All repairs with prescribed public values in Step 2 of Theorem 11.7

## Implementation notes

Use the two functors of (11.8) on objects before separating the kernel
entries. Passing to isomorphism classes would identify different repairs
at the same public value. The fiber below uses the local projections
themselves, so its predicate can be tested on each member separately.
-/

noncomputable section
namespace SHIGURE.Ariadne.Visible
open Assembly Unify
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
  (S : Set L.Candidate)

/-- Step 2 of Theorem 11.7. On a closed cover retaining all shared edges,
the public tests and the unrestricted kernel entries classify actual repairs. -/
def repairSplit : Repair H L S ≃ Data C S × (∀ i, Hidden (C i)) :=
  Equiv.trans {
    toFun := (coordinates C outside S).obj
    invFun := (recover C outside cover S).obj
    left_inv A := CategoryTheory.Functor.congr_obj (coordinates_recover C outside cover S) A
    right_inv a := CategoryTheory.Functor.congr_obj (recover_coordinates C outside cover S) a }
    (Visible.split C S)

include outside cover in
/-- Existence in Step 2 of Theorem 11.7 for any permission set.
Each kernel contains zero, so no private variable enters the criterion. -/
theorem nonempty_repair_iff : Nonempty (Repair H L S) ↔ Nonempty (Data C S) := by
  constructor
  · rintro ⟨A⟩
    exact ⟨(repairSplit C outside cover S A).1⟩
  · rintro ⟨d⟩
    exact ⟨(repairSplit C outside cover S).symm (d, fun _ => 0)⟩

variable {S}

/-- The local projection of the inverse of `repairSplit` returns both
coordinates of (11.9) on every member of the cover. -/
theorem recover_point (d : Data C S) (a : ∀ i, Hidden (C i)) (i : J) :
    ((project (C i) S).obj ((repairSplit C outside cover S).symm (d, a))).point =
      (d.z i, a i) :=
  congrArg (fun p : (C i).Obj => p.point)
    (project_recover C outside cover ((Visible.split C S).symm (d, a)) i)

/-- Read a retained edge directly from the repair reconstructed by `repairSplit`.
This includes every candidate and each shared always-allowed edge of (11.9). -/
theorem recover_public (d : Data C S) (a : ∀ i, Hidden (C i)) (i : J)
    (e : (C i).U.edges) (he : e.val ∈ Partition.publicEdges L (C i).O) :
    ((repairSplit C outside cover S).symm (d, a)).coord e.val = (d.z i).val.val.val e := by
  let p := (project (C i) S).obj ((repairSplit C outside cover S).symm (d, a))
  have h : (C i).value p e = (d.z i).val.val.val e :=
    congrArg (fun z : Values (C i) => z.val.val.val e)
      (congrArg Prod.fst (recover_point C outside cover d a i))
  rw [← correction (C i) _ e]
  rcases he with hc | ⟨_, ho⟩
  · exact ((C i).get_candidate p e hc).symm.trans h
  · exact ((C i).get_shared p e ho).symm.trans h

/-- The fixed-public-value assertion of Step 2 of Theorem 11.7.
For any compatible datum, projection onto the kernel entries enumerates
the entire fiber without repetitions. -/
def fiberEquiv (d : Data C S) :
    {A : Repair H L S // ∀ i, ((project (C i) S).obj A).point.1 = d.z i} ≃
      (∀ i, Hidden (C i)) where
  toFun A i := ((project (C i) S).obj A.val).point.2
  invFun a := ⟨(repairSplit C outside cover S).symm (d, a),
    fun i => congrArg Prod.fst (recover_point C outside cover d a i)⟩
  left_inv A := by
    apply Subtype.ext
    apply coordinates_injective C outside cover
    apply Glue.ext
    funext i
    apply Fiber.Object.ext
    exact (recover_point C outside cover d
      (fun j => ((project (C j) S).obj A.val).point.2) i).trans
        (Prod.ext (A.property i).symm rfl)
  right_inv a := funext fun i => congrArg Prod.snd (recover_point C outside cover d a i)

end SHIGURE.Ariadne.Visible
