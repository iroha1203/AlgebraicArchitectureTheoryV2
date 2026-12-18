import Formal.SHIGURE.Part4.DeformationsObstructions.LoopExpression

/-! # Ascending triples suffice for Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} (g : Transitions D)
  {A B : Region U} {i j k l : I}
variable (a : Family D)

/-- Only these expressions on the strictly increasing triples need
to be tested. -/
def Ordered : Prop := ∀ s : Simplex I 2,
  expression g a (overlap_le U s 0) (overlap_le U s 1) (overlap_le U s 2) = 1

/-- The ordered test is exactly the ordinary coherence of transitions. -/
theorem ordered_iff : Ordered g a ↔ (correct g a).Coherent := by
  unfold Ordered Transitions.Coherent
  apply forall_congr'
  intro s
  rw [equation,Transitions.entry_of_lt _ _ _ (s.strictMono (by decide)),
    Transitions.entry_of_lt _ _ _ (s.strictMono (by decide)),
    Transitions.entry_of_lt _ _ _ (s.strictMono (by decide))]

/-- The ordered test suffices on all common domains, for every
permutation and all repetitions of indices. -/
theorem all_iff : Ordered g a ↔
    ∀ (B : Region U) (i j k : I) (hi : B ≤ piece U i) (hj : B ≤ piece U j)
      (hk : B ≤ piece U k), expression g a hi hj hk = 1 := by
  constructor
  · intro h B i j k hi hj hk
    exact (equation g a hi hj hk).mpr (((ordered_iff g a).mp h).entry_comp hi hj hk)
  · intro h s
    exact h _ _ _ _ (overlap_le U s 0) (overlap_le U s 1) (overlap_le U s 2)

end SHIGURE.Banded.Loop
