import Formal.SHIGURE.Part4.Ariadne.ReassembleEquivalence

/-! # Internal coordinates and actions after assembly in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Reassemble
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Recode
variable {W : Closed K} {S T : Set L.Candidate}
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (D : Chart k L H) (hc : Closed.union (fun i => (C i).U) = D.U)

/-- The parent stores the full kernel entry after subtracting the lift
from the private projection of the glued correction. -/
theorem internal_entry (a : Glue C S) :
    let A := ((familyCoding C outside hc S).get.obj a).obj
    let p := ((assemble C outside D hc S).obj a).obj.point
    let M := actual k D.lin L D.O D.U H D.fixed
    p.2.val = (Partition.split k L D.O D.U R (Space.correction k A)).1 -
      D.lift.lift (residual M p.1) := rfl

/-- The comparison square is retained as the original vertex label. -/
theorem assembled_label {a a' : Glue C S} (f : a ⟶ a') :
    label (((assemble C outside D hc S).map f).hom) =
      ((familyCoding C outside hc S).get.map f).hom.vertex := rfl

/-- The internal action on the parent is the displacement with its
section component removed, including on newly internal edges. -/
theorem internal_action {a a' : Glue C S} (f : a ⟶ a') :
    let F := assemble C outside D hc S
    let b := label (F.map f).hom
    let M := actual k D.lin L D.O D.U H D.fixed
    (F.obj a').obj.point.2.val = (F.obj a).obj.point.2.val +
      (M.a b - D.lift.lift (M.D.rangeRestrict (M.a b))) := by
  intro F b M
  exact congrArg (fun p : Point M => p.2.val) (target (F.map f).hom)

/-- Recovering one separated child restricts the parent's operation. -/
theorem separate_get (a : D.Scoped S) (i : J) :
    (D.get.obj a.obj).restrict (Regional.inside _ hc i) =
      (C i).get.obj (((separate C outside D hc S).obj a).point i) :=
  (get_child C hc ((parent D S).get.obj a) i).symm

/-- After reassembly, the parent and child give exactly the same actual
repair on the child, including the predetermined padding. -/
theorem assembled_restrict (a : Glue C S) (i : J) :
    (D.get.obj ((assemble C outside D hc S).obj a).obj).restrict (Regional.inside _ hc i) =
      (C i).get.obj (a.point i) := by
  rw [separate_get C outside D hc]
  have e : (separate C outside D hc S).obj ((assemble C outside D hc S).obj a) = a :=
    CategoryTheory.Functor.congr_obj (assemble_separate C outside D hc S) a
  rw [e]

/-- Every candidate is read in the same public coordinate on both levels. -/
theorem assembled_candidate (a : Glue C S) (i : J) (d : L.Candidate)
    (hd : d.val ∈ (C i).U.edges) :
    D.value ((assemble C outside D hc S).obj a).obj
      ⟨d.val, (Regional.inside _ hc i).2.1 hd⟩ =
      (C i).value (a.point i) ⟨d.val, hd⟩ := by
  rw [D.get_candidate _ _ d.property, (C i).get_candidate _ _ d.property,
    ← assembled_restrict C outside D hc a i, Patch.edge_restrict]
  rfl

end SHIGURE.Ariadne.Reassemble
