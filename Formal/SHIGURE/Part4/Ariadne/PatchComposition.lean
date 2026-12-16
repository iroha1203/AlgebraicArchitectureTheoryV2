import Formal.SHIGURE.Part4.Ariadne.PatchData

/-! # Strict restriction of repair groupoids in Theorem 11.6

The object equalities account for the padding of omitted edges.
Transport along these equalities acts trivially at every vertex,
so the comparison on the overlap of a global repair has unit components.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R}

/-- Theorem 11.6 API. Simplify transport between equal local repairs to
the vertical unit at each retained vertex. -/
@[simp] theorem LocalReident.eqToHom_app {A B : LocalRepair H P U} (e : A = B)
    (x : U.vertices) : LocalReident.app (eqToHom e) x = 1 := by
  cases e
  rfl

namespace Patch

/-- For the functors in (11.6), compare arrow components directly once
the underlying repairs on the target piece agree. -/
private theorem functor_ext {C : Type*} [Category C] {F G : C ⥤ LocalRepair H P U}
    (hobj : ∀ A, F.obj A = G.obj A)
    (happ : ∀ (A B : C) (f : A ⟶ B) (x : U.vertices), (F.map f).app x = (G.map f).app x) :
    F = G := by
  refine CategoryTheory.Functor.ext hobj ?_
  intro A B f
  apply LocalReident.ext
  intro x
  rw [LocalReident.comp_app, LocalReident.comp_app, LocalReident.eqToHom_app,
    LocalReident.eqToHom_app, one_mul, mul_one]
  exact happ A B f x

/-- Theorem 11.6 API. Restriction to the same closed piece preserves
all local repairs and their reidentifications. -/
theorem restrict_id (H : Frame K R) (P U : Closed K) :
    restrict H P (Closed.Sub.refl U) = 𝟭 _ := by
  apply functor_ext
  · exact fun A => A.restrict_refl
  · exact fun _ _ _ _ => rfl

/-- Theorem 11.6 API. Restricting through an intermediate closed piece
agrees with direct restriction to the smaller piece. -/
theorem restrict_comp (H : Frame K R) (P : Closed K) (i : U.Sub W) (k : W.Sub Z) :
    restrict H P k ⋙ restrict H P i = restrict H P (i.trans k) := by
  apply functor_ext
  · exact fun A => A.restrict_trans i k
  · exact fun _ _ _ _ => rfl

/-- Theorem 11.6 API. With all candidates permitted, either projection
through a covering piece gives the same functor on the overlap. -/
theorem project_comp (H : Frame K R) (L : Layout K) (i : U.Sub W) :
    project H L W ⋙ restrict H L.P i = project H L U := by
  apply functor_ext
  · exact fun A => LocalRepair.restrict_ofGlobal A i
  · exact fun _ _ _ _ => rfl

end Patch
end SHIGURE.Ariadne
