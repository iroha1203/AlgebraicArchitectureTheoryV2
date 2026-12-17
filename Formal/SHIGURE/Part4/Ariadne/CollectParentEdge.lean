import Formal.SHIGURE.Part4.Ariadne.CollectData
import Formal.SHIGURE.Part4.Ariadne.ReassembleCoordinates

/-! # The finite search on an intermediate region in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Collect
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  {S : Set L.Candidate}
  (D : Chart k L H) (hc : Closed.union (fun i => (C i).U) = D.U)
  (l : List J) (complete : ∀ i, i ∈ l)
include complete

/-- Step 5. For an edge inside the parent, search the children only.
The answer still agrees with decoding the parent if the value has
become internal at this step of the assembly. -/
theorem parent_edge [∀ i, DecidablePred (· ∈ (C i).U.edges)] (a : Glue C S) (d : D.U.edges) :
    read (A := fun e : Edge V => R.A e.2.1) (fun i => (C i).U.edges)
      (fun i => ((C i).get.obj (a.point i)).solve.h.val) d.val l =
      some ((D.get.obj ((Reassemble.assemble C out D hc S).obj a).obj).solve.h.val d) := by
  have hd : d.val ∈ (Closed.union (fun i => (C i).U)).edges := hc.symm ▸ d.property
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hd
  refine read_eq _ _ _ _ _ ⟨i, complete i, hi⟩ ?_
  intro j hj
  rw [← Reassemble.assembled_restrict C out D hc a j, Patch.edge_restrict]
  rfl

end SHIGURE.Ariadne.Collect
