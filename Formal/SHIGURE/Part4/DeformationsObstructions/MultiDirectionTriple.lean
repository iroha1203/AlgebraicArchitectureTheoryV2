import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLowerPoints

/-! # All linear coordinates of the lower point in Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- Reading the lower point on any element of A yields the prescribed
intrinsic tangent directions. The three pair coordinates may depend on
both the element and the correction choice. -/
theorem lower_at (c : Corrections S u v w) (x : A) :
    ∃ r s t : k, c.lower.point x =
      (tripleTop k).project (pack₃ (algebraMap A k x)
        (direction S u x).snd (direction S v x).snd (direction S w x).snd r s t 0) := by
  obtain ⟨p,rfl⟩ := S.aeval_val_surjective x
  have he : c.lower.point.comp (aeval S.val) =
      (tripleTop k).project.comp (aeval (c.inputs 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,aeval_X,c.lower_apply]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,center_eval,direction_eval,direction_eval,
    direction_eval,Corrections.inputs_eq,(expands _ p).three]
  exact ⟨_,_,_,(lower_triple ..).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Intrinsic characterization of the entire fiber of lower points. -/
theorem lower_fiber (f : A →ₐ[k] (tripleTop k).Lower) :
    (∃ c : Corrections S u v w, c.lower.point = f) ↔
      ∀ x : A, ∃ r s t : k, f x =
        (tripleTop k).project (pack₃ (algebraMap A k x)
          (direction S u x).snd (direction S v x).snd (direction S w x).snd r s t 0) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact lower_at S u v w c
  · intro h
    choose r s t he using h
    apply (lower_points S u v w f).mp
    refine ⟨r ∘ S.val,s ∘ S.val,t ∘ S.val,fun i => ?_⟩
    have q := he (S.val i)
    rw [direction_apply,direction_apply,direction_apply] at q
    exact q

end SHIGURE.Mixed
