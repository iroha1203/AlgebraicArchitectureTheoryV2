import Formal.SHIGURE.Part4.Ariadne.MayerComponents
import Formal.SHIGURE.Part4.Ariadne.MayerCriterion
import Formal.SHIGURE.Part4.Ariadne.SectionsExact

/-! # Short exactness of (11.6) in each cell degree -/

noncomputable section
namespace SHIGURE.Ariadne.Mayer
open CategoryTheory Quiver Limits LocalKernel
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (P U W : Closed K) (H : Frame K R)

/-- Short exactness at the level of vertices. -/
theorem short0 (c : Closed.Covers (pieces U W)) :
    (atDegree P U W H 0).ShortExact := by
  have h (a) : a ∈ U.vertices ∨ a ∈ W.vertices := by
    obtain ⟨b, hb⟩ := c.vertices a
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  refine short_of_equiv _ AddEquiv.ulift
    ((coordinates (complex P U H) (complex P W H) 0).trans
      (AddEquiv.prodCongr AddEquiv.ulift AddEquiv.ulift))
    AddEquiv.ulift _ _ ?_ ?_
    (Piece.short_exact R.A P.vertices U.vertices W.vertices h)
  · intro x
    exact congrArg (fun z => (z.1.down, z.2.down)) (pair_apply P U W H 0 x)
  · intro y
    exact congrArg ULift.down (difference_apply P U W H 0 y)

/-- Short exactness at the level of edges. -/
theorem short1 (c : Closed.Covers (pieces U W)) :
    (atDegree P U W H 1).ShortExact := by
  have h (a) : a ∈ U.edges ∨ a ∈ W.edges := by
    obtain ⟨b, hb⟩ := c.edges a
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  refine short_of_equiv _ AddEquiv.ulift
    ((coordinates (complex P U H) (complex P W H) 1).trans
      (AddEquiv.prodCongr AddEquiv.ulift AddEquiv.ulift))
    AddEquiv.ulift _ _ ?_ ?_
    (Piece.short_exact (fun e : Edge V => R.A e.2.1) P.edges U.edges W.edges h)
  · intro x
    exact congrArg (fun z => (z.1.down, z.2.down)) (pair_apply P U W H 1 x)
  · intro y
    exact congrArg ULift.down (difference_apply P U W H 1 y)

/-- Short exactness at the level of faces. -/
theorem short2 (c : Closed.Covers (pieces U W)) :
    (atDegree P U W H 2).ShortExact := by
  have h (a) : a ∈ U.faces ∨ a ∈ W.faces := by
    obtain ⟨b, hb⟩ := c.faces a
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  refine short_of_equiv _ AddEquiv.ulift
    ((coordinates (complex P U H) (complex P W H) 2).trans
      (AddEquiv.prodCongr AddEquiv.ulift AddEquiv.ulift))
    AddEquiv.ulift _ _ ?_ ?_
    (Piece.short_exact (fun f : K.F => R.A (K.tgt f)) P.faces U.faces W.faces h)
  · intro x
    exact congrArg (fun z => (z.1.down, z.2.down)) (pair_apply P U W H 2 x)
  · intro y
    exact congrArg ULift.down (difference_apply P U W H 2 y)

/-- Short exactness at the level of triples. -/
theorem short3 (c : Closed.Covers (pieces U W)) :
    (atDegree P U W H 3).ShortExact := by
  have h (a) : a ∈ U.triples ∨ a ∈ W.triples := by
    obtain ⟨b, hb⟩ := c.triples a
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  refine short_of_equiv _ AddEquiv.ulift
    ((coordinates (complex P U H) (complex P W H) 3).trans
      (AddEquiv.prodCongr AddEquiv.ulift AddEquiv.ulift))
    AddEquiv.ulift _ _ ?_ ?_
    (Piece.short_exact (fun g : K.G => R.A (K.finish g)) P.triples U.triples W.triples h)
  · intro x
    exact congrArg (fun z => (z.1.down, z.2.down)) (pair_apply P U W H 3 x)
  · intro y
    exact congrArg ULift.down (difference_apply P U W H 3 y)

end SHIGURE.Ariadne.Mayer
