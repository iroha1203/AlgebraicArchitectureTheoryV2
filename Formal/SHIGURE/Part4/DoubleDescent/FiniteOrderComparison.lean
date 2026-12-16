import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderStep

/-! # Assembling a comparison one direction at a time

## Implementation notes

Only the faithfulness needed for detecting equations is used to
construct the restriction. Full recovery in the selected direction
is invoked to prove that it is an equivalence. Reassembly returns
the result to the original index type.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder.Step
open CategoryTheory Residual
universe w u v a b k
variable {I : Type w} {X : Diagram.{w,u,v} I} {i : I} {Y : Diagram.{w,u,v} (Rest i)}
  (S : Step X i Y) (h : S.Effective)

/-- Insert the selected direction, keeping the original chart order. -/
def extend (h : S.Effective) : Y.Local ⥤ X.Local := by
  letI := h.diagonals
  letI := h.triples
  letI := h.common
  exact Face.addAxis (X.through i) S.F S.G S.L Y.equations (fun j => X.equations j.val)
    Y.face (away X.face i) S.single S.pair S.top S.side ⋙
    reassemble (fun j => (X.equations j).valid) X.face i

/-- The comparison still uses the prescribed chart map. -/
theorem extend_map {U V : Y.Local} (f : U ⟶ V) :
    ((S.extend h).map f).hom.app = (S.F.map f.hom.app).hom.app := rfl

/-- All transitions, objects and maps are recovered by one-direction descent. -/
theorem extend_equiv : (S.extend h).IsEquivalence := by
  letI := h.diagonals
  letI := h.triples
  letI := h.common
  letI := Face.addAxis_equiv (X.through i) S.F S.G S.L Y.equations
    (fun j => X.equations j.val) Y.face (away X.face i) S.single S.pair S.top S.side
    h.charts h.overlaps
  letI := reassemble_equiv (fun j => (X.equations j).valid) X.face i
  unfold extend
  infer_instance

end SHIGURE.Transition.FiniteOrder.Step
