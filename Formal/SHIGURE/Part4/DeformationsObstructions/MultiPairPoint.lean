import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairCorrection
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBiMap
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiIso
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLower

/-! # Existence of the two-parameter point of Theorem 12.16(1) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v : Tangent S)

/-- The pair condition in O is exactly the correction equation of
Theorem 12.16(2). -/
theorem mixed_zero :
    mixed S u v = 0 ↔ ∃ w, jacobian S w + binary S u v = 0 :=
  class_zero _ _

/-- Vanishing is equivalent to a point of the polynomial quotient with
the prescribed two first derivatives. The mixed coefficient may vary. -/
theorem pair_exists :
    (∃ f : A →ₐ[k] Variables k 2, ∃ w : Ambient ι k,
      ∀ i, pairIso k (f (S.val i)) = pairAt (center S) u.val v.val w i) ↔
    mixed S u v = 0 := by
  rw [mixed_zero]
  constructor
  · rintro ⟨f,w,h⟩
    exact ⟨w,(pair_point_iff S u v w).mp ⟨(pairIso k).toAlgHom.comp f,h⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨f,hf⟩ := (pair_point_iff S u v w).mpr h
    refine ⟨(pairIso k).symm.toAlgHom.comp f,w,fun i => ?_⟩
    exact ((pairIso k).apply_symm_apply _).trans (hf i)

/-- The same criterion phrased as a lift of the intrinsic lower point,
making the presentation comparison of Theorem 12.16(4) applicable. -/
theorem pair_lift :
    mixed S u v = 0 ↔
      ∃ g : A →ₐ[k] Pair k, (pairTop k).project.comp g = (binaryPoint S u v).point := by
  rw [mixed_apply,binary_class,Based.specified_zero]

/-- Reading the reduction on each generator recovers the allowed
correction from any lift, including the case of no variables. -/
theorem lift_coordinates (g : A →ₐ[k] Pair k) :
    (pairTop k).project.comp g = (binaryPoint S u v).point ↔
      ∃ w : Ambient ι k, ∀ i, g (S.val i) = pairAt (center S) u.val v.val w i := by
  constructor
  · intro h
    have e (i : ι) : ∃ d, g (S.val i) = pack₂ (center S i) (u.val i) (v.val i) d := by
      have hx := (DFunLike.congr_fun h (S.val i)).trans (binary_point S u v i)
      rw [AlgHom.comp_apply,pairAt_apply] at hx
      obtain ⟨a,b,c,d,hd⟩ := pair_cases (g (S.val i))
      rw [hd,lower_pair] at hx
      rw [hd,hx.1,hx.2.1,hx.2.2]
      exact ⟨d,rfl⟩
    exact ⟨fun i => (e i).choose,fun i => (e i).choose_spec⟩
  · rintro ⟨w,h⟩
    apply point_ext S
    intro i
    rw [AlgHom.comp_apply,h,binary_point,pairAt_apply,pairAt_apply,lower_pair]
    exact ⟨rfl,rfl,rfl⟩

end SHIGURE.Mixed
