import Formal.SHIGURE.Part4.Ariadne.StrictifyData

/-! # Necessity of the triple cocycle condition in Theorem 11.6

The comparison triangles can be read at a single vertex, so this direction
works for an arbitrary family of closed pieces.
-/

noncomputable section
namespace SHIGURE.Ariadne.Strictify
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type o} {U : J → Closed K} {H : Frame K R}

namespace Family

/-- Converse to the strictification in Theorem 11.6. If the isomorphisms
to the restrictions of one global repair respect the prescribed links,
cancelling the third comparison gives the triple equation. -/
theorem necessary (L : Layout K) (T : Family H L.P U) (D : Repair H L Set.univ)
    (e : ∀ i, T.obj i ≅ LocalRepair.ofGlobal D (U i))
    (h : ∀ (i j : J) (x : V) (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices),
      (e i).hom.app ⟨x, hi⟩ = (e j).hom.app ⟨x, hj⟩ * (T.link i j).hom.app ⟨x, hi, hj⟩) :
    T.Cocycle := by
  intro i j k x hi hj hk
  have triangle_coord (a b : J) (ha : x ∈ (U a).vertices) (hb : x ∈ (U b).vertices) :
      (e a).hom.vertex.val ⟨x, ha⟩ = T.entry a b x ha hb + (e b).hom.vertex.val ⟨x, hb⟩ := by
    rw [add_comm]
    exact (R.coordinates x).injective (congrArg Additive.ofMul (h a b x ha hb))
  refine add_right_cancel (b := (e k).hom.vertex.val ⟨x, hk⟩) ?_
  rw [add_assoc, ← triangle_coord j k hj hk, ← triangle_coord i j hi hj,
    ← triangle_coord i k hi hk]

end Family
end SHIGURE.Ariadne.Strictify
