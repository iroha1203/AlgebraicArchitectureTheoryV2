import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicExt

/-! # Linear identification of the public spaces in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Partition
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)

/-- The public coordinates themselves agree linearly, even before
imposing the face equations. The projection uses no section of the
private image and does not depend on a permission set. -/
def publicLine : Public k (layout e L) (project e ⁻¹' O) (part e U) F.selection ≃ₗ[k] Public k L O U R where
  toFun := F.readOld k L h O U
  invFun := F.readNew k L h O U
  left_inv z := by
    apply F.public_new_ext k L h O U out
    intro b hb hp
    exact (F.readNew_keep k L h O U _ b hb hp).trans (F.readOld_keep k L h O U z b hb hp)
  right_inv z := by
    apply public_old_ext k L h O U out
    intro b hb hp
    exact (F.readOld_keep k L h O U _ b hb hp).trans (F.readNew_keep k L h O U z b hb hp)
  map_add' z w := by
    apply public_old_ext k L h O U out
    intro b hb hp
    exact (F.readOld_keep k L h O U (z+w) b hb hp).trans
      (congrArg₂ (· + ·) (F.readOld_keep k L h O U z b hb hp)
        (F.readOld_keep k L h O U w b hb hp)).symm
  map_smul' r z := by
    apply public_old_ext k L h O U out
    intro b hb hp
    exact (F.readOld_keep k L h O U (r • z) b hb hp).trans
      (congrArg (r • ·) (F.readOld_keep k L h O U z b hb hp)).symm

end Factor

end SHIGURE.Ariadne.Subdivision
