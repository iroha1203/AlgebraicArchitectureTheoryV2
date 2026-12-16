import Formal.SHIGURE.Part4.Ariadne.RecodeDisplay

/-! # Comparison functors for the vertex bases of Theorem 11.7 -/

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
open Module
variable {I I' I'' : V → Type*}
  (b : ∀ x, Basis (I x) k (R.A x)) (b' : ∀ x, Basis (I' x) k (R.A x))
  (b'' : ∀ x, Basis (I'' x) k (R.A x))
variable (C : J → Chart k L H) (S : Set L.Candidate)
variable (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

/-- All repairs and reidentifications written in the input kernel bases. -/
def input : Coding (Repair H L S) (Display b C S) :=
  chain (charts C outside cover S) (reindex (decode b C S))

/-- Comparison for arbitrary bases at every vertex. -/
def convert : Display b C S ⥤ Display b' C S :=
  changeTo (input b C S outside cover) (input b' C S outside cover)

/-- The same actual operations, lifts and comparisons are recovered. -/
theorem convert_restore :
    convert b b' C S outside cover ⋙ (input b' C S outside cover).get =
      (input b C S outside cover).get :=
  restore _ _

/-- Comparison through any third set of input coordinates is coherent. -/
theorem convert_trans :
    convert b b' C S outside cover ⋙ convert b' b'' C S outside cover =
      convert b b'' C S outside cover :=
  Recode.trans _ _ _

/-- Returning to the abstract public and private values removes every basis choice. -/
theorem convert_decoded :
    convert b b' C S outside cover ⋙ inducedFunctor (decode b' C S) =
      inducedFunctor (decode b C S) :=
  reindex_change (charts C outside cover S) _ _

/-- Both coordinates in the array supplied to the comparison. -/
def pairAt (a : Display b C S) (i : J) (d : (C i).U.edges) :=
  (show Set.range (entries b C S) from a).val i d

/-- Even if the private space vanishes, all candidate values undergo
the coordinate change at the target of their original edge. -/
theorem convert_pair (a : Display b C S) (i : J) (d : (C i).U.edges) :
    let p := pairAt b C S a i d
    pairAt b' C S ((convert b b' C S outside cover).obj a) i d =
      (convertAt b b' d.val.2.1 p.1, convertAt b b' d.val.2.1 p.2) := by
  have h : decode b' C S ((convert b b' C S outside cover).obj a) = decode b C S a :=
    CategoryTheory.Functor.congr_obj (convert_decoded b b' C S outside cover) a
  unfold pairAt
  rw [← decoded b' C S, ← decoded b C S, h]
  exact Prod.ext (convert_repr b b' _ _).symm (convert_repr b b' _ _).symm

end SHIGURE.Ariadne.Recode
