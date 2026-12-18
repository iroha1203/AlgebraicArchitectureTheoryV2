import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLowerLaws

/-! # All lower points of Theorem 12.16(4) with the chosen directions -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- A lower point together with its linear and mixed coordinates is
exactly the point associated to a choice of pair corrections. -/
theorem lower_points (g : A →ₐ[k] (tripleTop k).Lower) :
    (∃ x y z : Ambient ι k, ∀ i, g (S.val i) =
      (tripleTop k).project (tripleAt (center S) u.val v.val w.val x y z 0 i)) ↔
    ∃ c : Corrections S u v w, c.lower.point = g := by
  constructor
  · rintro ⟨x,y,z,h⟩
    obtain ⟨a,b,d⟩ := lower_laws S u v w g x y z h
    let c : Corrections S u v w := ⟨x,y,z,a,b,d⟩
    exact ⟨c,point_ext S fun i => (c.lower_apply i).trans (h i).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c.x,c.y,c.z,c.lower_apply⟩

/-- Distinct corrections give distinct lower points, even when they
lead to the same class in the obstruction space. -/
theorem lower_injective :
    Function.Injective (fun c : Corrections S u v w => c.lower.point) := by
  intro c d h
  have e (i : ι) : c.x i = d.x i ∧ c.y i = d.y i ∧ c.z i = d.z i := by
    have q : c.lower.point (S.val i) = d.lower.point (S.val i) :=
      DFunLike.congr_fun h _
    rw [c.lower_apply,d.lower_apply,Corrections.inputs_eq,Corrections.inputs_eq,tripleAt_apply,tripleAt_apply,
      lower_triple] at q
    exact q.2.2.2.2
  have x : c.x = d.x := funext fun i => (e i).1
  have y : c.y = d.y := funext fun i => (e i).2.1
  have z : c.z = d.z := funext fun i => (e i).2.2
  cases c
  cases d
  exact Corrections.mk.injEq .. |>.mpr ⟨x,y,z⟩

end SHIGURE.Mixed
