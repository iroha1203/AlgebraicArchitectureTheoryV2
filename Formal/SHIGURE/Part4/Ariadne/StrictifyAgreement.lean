import Formal.SHIGURE.Part4.Ariadne.StrictifyGauge

/-! # Strict agreement of the moved local repairs of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Strictify
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type o} {P : Closed K} {U : J → Closed K} {H : Frame K R} {L : Layout K}

namespace Family
variable (T : Family H P U) (c : Closed.Covers U)

/-- Move each repair using its vertex cochain. -/
def aligned (i : J) : LocalRepair H P (U i) := Binary.moved (T.obj i) (T.gauge c i)

/-- The actual comparison to the aligned repair. -/
def alignment (i : J) : T.obj i ⟶ T.aligned c i :=
  Binary.moveHom (T.obj i) (T.gauge c i)

/-- Both paths in the triangle of comparisons have the same vertex cochain. -/
theorem triangle (ht : T.Cocycle) (i j : J) :
    (Patch.restrictHom ((U i).inter_left (U j)) (T.alignment c i)).vertex =
      ((T.link i j).hom ≫ Patch.restrictHom ((U i).inter_right (U j))
        (T.alignment c j)).vertex := by
  rw [LocalReident.vertex_comp, Patch.vertex_restrict, Patch.vertex_restrict, alignment,
    alignment, Binary.move_vertex, Binary.move_vertex]
  apply Subtype.ext
  exact funext fun x => T.gauge_eq c ht i j x.val x.property.1 x.property.2

/-- Agreement holds for the actual repairs, including their lifts. -/
theorem strict (ht : T.Cocycle) (i j : J) :
    (T.aligned c i).restrict ((U i).inter_left (U j)) =
      (T.aligned c j).restrict ((U i).inter_right (U j)) :=
  Binary.same_target _ _ (T.triangle c ht i j)

/-- The original overlap isomorphism is accounted for at every vertex. -/
theorem triangle_app (ht : T.Cocycle) (i j : J) (x : V)
    (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices) :
    (T.alignment c i).app ⟨x, hi⟩ = (T.alignment c j).app ⟨x, hj⟩ *
      (T.link i j).hom.app ⟨x, hi, hj⟩ :=
  Binary.app_of_vertex _ _ (T.triangle c ht i j) ⟨x, hi, hj⟩

end Family
end SHIGURE.Ariadne.Strictify
