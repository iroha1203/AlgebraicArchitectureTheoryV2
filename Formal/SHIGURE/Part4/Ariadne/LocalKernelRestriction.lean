import Formal.SHIGURE.Part4.Ariadne.LocalKernelProjection
import Formal.SHIGURE.Part4.Ariadne.LocalKernelNested

/-! # Restriction of the complexes on nested closed pieces in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.LocalKernel
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {U W Z : Closed K} (P : Closed K) (R : Selection p q X) (h : U.Sub W)

/-- Restriction degree by degree, preserving the names on intersections. -/
def component : ∀ n : ℕ, terms P W R n ⟶ terms P U R n
  | 0 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (res0 P R h))
  | 1 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (res1 P R h))
  | 2 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (res2 P R h))
  | 3 => AddCommGrpCat.ofHom (Four.raised.{max u v s r t} (res3 P R h))
  | _ + 4 => 𝟙 _

/-- The squares for each inclusion of closed pieces commute in the common universe. -/
theorem component_comm (n : ℕ) :
    component P R h n ≫ maps P U R n = maps P W R n ≫ component P R h (n + 1) := by
  match n with
  | 0 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (d0_res P R h x.down))
  | 1 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (d1_res P R h x.down))
  | 2 => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      congrArg ULift.up (d2_res P R h x.down))
  | 3 | _ + 4 => rfl

variable {R} (H : Frame K R)

/-- The two maps to the overlap in (11.6) are instances of this cochain map. -/
def restriction (a : U.Sub W) : complex P W H ⟶ complex P U H :=
  CochainComplex.ofHom _ _ (Four.sq _ _ _ (d1_d0 P W H) (d2_d1 P W H))
    _ _ (Four.sq _ _ _ (d1_d0 P U H) (d2_d1 P U H))
    (component P R a) (component_comm P R a)

/-- Read a restriction in any degree. -/
theorem restriction_f (n : ℕ) : (restriction P H h).f n = component P R h n := rfl

/-- Identity inclusions preserve the whole complex. -/
theorem restriction_id : restriction P H (Closed.Sub.refl U) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- Successive restrictions equal direct restriction. -/
theorem restriction_comp (k : W.Sub Z) :
    restriction P H k ≫ restriction P H h = restriction P H (h.trans k) := by
  apply HomologicalComplex.Hom.ext
  funext n
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- Global projection factors through every larger closed piece. -/
theorem toPiece_comp : toPiece P W H ≫ restriction P H h = toPiece P U H := by
  apply HomologicalComplex.Hom.ext
  funext n
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

end SHIGURE.Ariadne.LocalKernel
