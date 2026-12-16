import Formal.SHIGURE.Part4.Ariadne.RecodeBasis

/-! # Independent choices of kernel bases across a closed cover -/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module Visible
variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U)) (S : Set L.Candidate)
  {I I' : J → Type*} (b : ∀ i, Basis (I i) k (Hidden (C i)))
  (c : ∀ i, Basis (I' i) k (Hidden (C i)))

/-- A single public datum and the coefficient vectors in the selected bases. -/
def expandAll : (Data C S × (∀ i, I i →₀ k)) ≃ Glue C S :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun i =>
    (b i).repr.symm.toEquiv)).trans (Visible.split C S).symm

/-- The global coding with a prescribed basis at each member of the cover. -/
def inBases : Coding (Repair H L S) (InducedCategory (Glue C S) (expandAll C S b)) :=
  chain (charts C outside cover S) (reindex (expandAll C S b))

/-- Changing all bases at once preserves every vertex comparison and kernel vector. -/
theorem expand_all_change :
    changeTo (inBases C outside cover S b) (inBases C outside cover S c) ⋙
      inducedFunctor (expandAll C S c) = inducedFunctor (expandAll C S b) :=
  reindex_change (charts C outside cover S) (expandAll C S b) (expandAll C S c)

/-- On objects the simultaneous change is the memberwise matrix action
on coefficients, with no change in the public data. -/
theorem all_coefficients (d : Data C S) (x : ∀ i, I i →₀ k) :
    (changeTo (inBases C outside cover S b) (inBases C outside cover S c)).obj (d, x) =
      (d, fun i => (c i).repr ((b i).repr.symm (x i))) := by
  have eq := CategoryTheory.Functor.congr_obj (expand_all_change C outside cover S b c) (d, x)
  exact (expandAll C S c).eq_symm_apply.mpr eq

end SHIGURE.Ariadne.Recode
