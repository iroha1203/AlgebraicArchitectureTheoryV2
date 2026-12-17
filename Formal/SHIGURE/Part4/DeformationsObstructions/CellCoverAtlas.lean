import Formal.SHIGURE.Part4.DeformationsObstructions.CellCoverMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasCuts
import Formal.SHIGURE.Part4.Ariadne.LocalKernelRestriction

/-! # The actual projection kernels on the entire intersection diagram -/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)

open LocalKernel
variable [Finite I] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  (P : Closed K) {R : Selection p q X} (H : Frame K R)

/-- On each intersection take the relative complex of the piece and
the intersection with the prescribed part, as in Theorem 11.6. -/
def diagram : (Region (sets U))ᵒᵖ ⥤ CochainComplex Ab.{max u v s r t} ℕ where
  obj A := complex P (part U A.unop) H
  map f := restriction P H (inclusion U (leOfHom f.unop))
  map_id _ := restriction_id P H
  map_comp _ _ := (restriction_comp P _ H _).symm

/-- Use the original global complex and its simultaneous projections. -/
def atlas : Atlas (sets U) (P.relative H) where
  pieces := diagram U P H
  cut A := toPiece P (part U A) H
  natural h := toPiece_comp P (inclusion U h) H

/-- Each component of the augmentation is the original lifted projection. -/
theorem cuts (A : Region (sets U)) (d : ℕ) :
    (atlas U P H).cuts d A = (LocalKernel.projection P (part U A) R d).hom := rfl



end SHIGURE.Ariadne.CellCover
