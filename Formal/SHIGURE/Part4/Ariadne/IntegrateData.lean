import Formal.SHIGURE.Part4.Ariadne.OmegaValue

/-! # What local repairs already imply in Theorem 11.6

## Implementation notes

The comparison with the global defect uses a relative cocycle.
The two local solutions already force the fixed face equations and
the three-cell condition, so these need not be imposed separately.
-/

noncomputable section
namespace SHIGURE.Ariadne.Integrate
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect Omega
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- On a prescribed face the differential of a relative correction is zero. -/
theorem fixed_face (A : LocalRepair H P U) (f : K.F) (hf : f ∈ P.faces)
    (hu : f ∈ U.faces) : H.delta f = 0 := by
  have h := (Piece.mem_relative (fun t : K.F => R.A (K.tgt t)) P.faces _).mp
    (LocalKernel.d1 P U R A.solve.h).property ⟨f, hu⟩ hf
  change U.d1 R A.solve.h.val ⟨f, hu⟩ = 0 at h
  rw [A.solve.equation, Pi.neg_apply, neg_eq_zero] at h
  exact h

/-- The differential of the defect vanishes on every retained three-cell. -/
theorem closed_cell (A : LocalRepair H P U) (g : K.G) (hu : g ∈ U.triples) :
    R.d2 K H.delta g = 0 := by
  have h := U.d2_d1 H A.solve.h.val
  rw [A.solve.equation, map_neg, neg_eq_zero, Closed.delta, U.d2_cut] at h
  exact congrFun h ⟨g, hu⟩

/-- The cover and actual repairs provide both hypotheses of the defect class. -/
theorem conditions (A : LocalRepair H P U) (B : LocalRepair H P W)
    (c : Closed.Covers (pieces U W)) : P.Fixed H ∧ H.Coherent := by
  constructor
  · intro f hf
    apply (H.delta_zero_iff f).mp
    obtain ⟨i, hi⟩ := c.faces f
    cases i
    · exact fixed_face B f hf hi
    · exact fixed_face A f hf hi
  · apply H.coherent_iff.mpr
    funext g
    obtain ⟨i, hi⟩ := c.triples g
    cases i
    · exact closed_cell B g hi
    · exact closed_cell A g hi

end SHIGURE.Ariadne.Integrate
