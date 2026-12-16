import Formal.SHIGURE.Part4.Ariadne.RegionalData

/-! # Assembling the objects of an intermediate region in Theorem 11.7

## Implementation notes

Each edge of the parent takes its correction from a child containing it.
Agreement on shared edges makes this independent of the choice. Checking
the equation on each retained face lets the parent be a proper region
even when no solution extends to the whole diagram.
-/

namespace SHIGURE.Ariadne.Regional
open CategoryTheory Quiver Piece
universe l u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P W : Closed K} {H : Frame K R} {J : Type l}
  (U : J → Closed K) (c : Closed.union U = W)

/-- Theorem 11.7, step 4. Strict agreement determines the relative
correction on the parent. Closure keeps both paths of each face in
the child used to check its equation. -/
theorem glue_solutions (a : ∀ i, LocalSolution H P (U i))
    (h : ∀ i j (e : Edge V) (hi : e ∈ (U i).edges) (hj : e ∈ (U j).edges),
      (a i).h.val ⟨e, hi⟩ = (a j).h.val ⟨e, hj⟩) :
    ∃! d : LocalSolution H P W, ∀ i, d.restrict (inside U c i) = a i := by
  let owner (e : W.edges) := (edge U c e).choose
  have covered (e : W.edges) : e.val ∈ (U (owner e)).edges := (edge U c e).choose_spec
  let x : W.C1 R := fun e => (a (owner e)).h.val ⟨e.val, covered e⟩
  have fixed : x ∈ LocalKernel.C1 P W R := by
    apply (mem_relative (fun e : Edge V => R.A e.2.1) P.edges x).mpr
    intro e he
    exact (mem_relative (fun e : Edge V => R.A e.2.1) P.edges _).mp
      (a (owner e)).h.property ⟨e.val, covered e⟩ he
  have agree (i : J) : (inside U c i).res1 R x = (a i).h.val := by
    funext e
    let w : W.edges := ⟨e.val, (inside U c i).2.1 e.property⟩
    exact h (owner w) i e.val (covered w) e.property
  have equation : W.d1 R x = -W.delta H := by
    funext f
    obtain ⟨i, hf⟩ := face U c f
    have eq : (inside U c i).res2 R (W.d1 R x) = (inside U c i).res2 R (-W.delta H) := by
      rw [← (inside U c i).d1_res, agree i, (a i).equation, map_neg]
      rfl
    exact congrFun eq ⟨f.val, hf⟩
  refine ⟨⟨⟨x, fixed⟩, equation⟩, fun i => LocalSolution.ext (Subtype.ext (agree i)), ?_⟩
  intro d hd
  apply LocalSolution.ext
  apply Subtype.ext
  funext e
  exact congrFun (congrArg Subtype.val (congrArg LocalSolution.h (hd (owner e))))
    ⟨e.val, covered e⟩

/-- Theorem 11.7, step 4. Recover the actual lifts and operations on
the parent from the shared edge coordinates and the child repairs. -/
theorem glue_repairs (A : ∀ i, LocalRepair H P (U i))
    (h : ∀ i j (e : Edge V) (hi : e ∈ (U i).edges) (hj : e ∈ (U j).edges),
      (A i).solve.h.val ⟨e, hi⟩ = (A j).solve.h.val ⟨e, hj⟩) :
    ∃! a : LocalRepair H P W, ∀ i, a.restrict (inside U c i) = A i := by
  obtain ⟨d, hd, hu⟩ := glue_solutions U c (fun i => (A i).solve) h
  refine ⟨d.realize, fun i => ?_, fun a ha => ?_⟩
  · apply (localRepairEquiv H P (U i)).injective
    change (d.realize.restrict (inside U c i)).solve = (A i).solve
    rw [LocalRepair.solve_restrict, LocalSolution.solve_realize]
    exact hd i
  · apply (localRepairEquiv H P W).injective
    change a.solve = d.realize.solve
    rw [LocalSolution.solve_realize]
    apply hu
    intro i
    rw [← LocalRepair.solve_restrict, ha i]

end SHIGURE.Ariadne.Regional
