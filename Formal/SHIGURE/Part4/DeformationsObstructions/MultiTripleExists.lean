import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLowerPoints

/-! # Existence with prescribed directions but free corrections in Theorem 12.16(3) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- An actual point over the polynomial quotient R₃ with the prescribed
tangents exists exactly when one correction choice has vanishing class. -/
theorem triple_exists :
    (∃ f : A →ₐ[k] Variables k 3, ∃ x y z t : Ambient ι k, ∀ i,
      tripleIso k (f (S.val i)) = tripleAt (center S) u.val v.val w.val x y z t i) ↔
      ∃ c : Corrections S u v w, classOf S c.residual = 0 := by
  constructor
  · rintro ⟨f,x,y,z,t,h⟩
    let g := (tripleIso k).toAlgHom.comp f
    obtain ⟨c,hc⟩ := (lower_points S u v w ((tripleTop k).project.comp g)).mp (by
      refine ⟨x,y,z,fun i => ?_⟩
      change (tripleTop k).project (tripleIso k (f (S.val i))) = _
      rw [h,tripleAt_apply,tripleAt_apply,lower_triple]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
    exact ⟨c,c.fixed_iff.mpr ⟨g,hc.symm⟩⟩
  · rintro ⟨c,h⟩
    obtain ⟨g,hg⟩ := c.fixed_iff.mp h
    obtain ⟨t,ht⟩ := (c.lift_iff g).mp hg
    refine ⟨(tripleIso k).symm.toAlgHom.comp g,c.x,c.y,c.z,t,fun i => ?_⟩
    exact ((tripleIso k).apply_symm_apply _).trans (ht i)

end SHIGURE.Mixed
