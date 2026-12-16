import Formal.SHIGURE.Part4.Ariadne.ReassembleObjects
import Formal.SHIGURE.Part4.Ariadne.ReassembleMaps

/-! # The two strictly inverse assembly functors at each intermediate region -/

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
  (c : Closed.union (fun i => (C i).U) = W)

/-- The child family is itself a strict coordinate system on actual repairs. -/
def familyCoding (S : Set L.Candidate) : Coding (Regional.Scoped H L W S) (Glue C S) where
  put := children C outside c S
  get := Unify.inverse _ (children_bijective C outside c S) (children_fullyFaithful C outside c S)
  put_get := Unify.comp_inverse _ (children_bijective C outside c S)
    (children_fullyFaithful C outside c S)
  get_put := Unify.inverse_comp _ (children_bijective C outside c S)
    (children_fullyFaithful C outside c S)

variable (D : Chart k L H) (hc : Closed.union (fun i => (C i).U) = D.U)

/-- Reconstruct actual edge values and vertex labels before re-encoding on the parent. -/
def assemble (S : Set L.Candidate) : Glue C S ⥤ D.Scoped S :=
  changeTo (familyCoding C outside hc S) (parent D S)

/-- Read the parent and restrict to each child before recovering its coordinates. -/
def separate (S : Set L.Candidate) : D.Scoped S ⥤ Glue C S :=
  changeTo (parent D S) (familyCoding C outside hc S)

/-- The original child values and all their arrows survive internalization. -/
theorem assemble_separate (S : Set L.Candidate) :
    assemble C outside D hc S ⋙ separate C outside D hc S = 𝟭 _ :=
  cancel (familyCoding C outside hc S) (parent D S)

/-- The exact parent point and each arrow are recovered. -/
theorem separate_assemble (S : Set L.Candidate) :
    separate C outside D hc S ⋙ assemble C outside D hc S = 𝟭 _ :=
  cancel (parent D S) (familyCoding C outside hc S)

/-- The assembled parent restores the glued actual operations and all vertex labels. -/
theorem assemble_restore (S : Set L.Candidate) :
    assemble C outside D hc S ⋙ (parent D S).get = (familyCoding C outside hc S).get :=
  restore (familyCoding C outside hc S) (parent D S)

/-- Starting at a permitted repair the two ways to take parent coordinates agree. -/
theorem children_assemble (S : Set L.Candidate) :
    children C outside hc S ⋙ assemble C outside D hc S = (parent D S).put := by
  change ((familyCoding C outside hc S).put ⋙ (familyCoding C outside hc S).get) ⋙
    (parent D S).put = _
  rw [(familyCoding C outside hc S).put_get]
  rfl

/-- Read both coordinates after projecting a permitted repair to the children. -/
theorem children_point (A : Regional.Scoped H L D.U S) :
    ((assemble C outside D hc S).obj ((children C outside hc S).obj A)).obj =
      D.put.obj A.obj :=
  congrArg ObjectProperty.FullSubcategory.obj
    (CategoryTheory.Functor.congr_obj (children_assemble C outside D hc S) A)

end SHIGURE.Ariadne.Reassemble
