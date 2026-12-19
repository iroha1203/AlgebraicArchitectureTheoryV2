import Formal.SHIGURE.Part5.Diagnostics.SpecifiedBase
import Mathlib.Algebra.AddTorsor.Defs

/-!
# 定理16.20　指定解全体への比較の核の作用

## Implementation notes

本文の非負性のうち次数 −1 の零性で、標準の類写像が次数 0 で同型になる。
類写像と同じ可換環上で二つの同型を構成し、指定解への作用では整数加群に適用する。
次数 0 の同型を二つの核の交わりに制限して作用群を同定する。原点となる解を選ぶと
移動量の計算にその選択が入るので、二解の差と閉元による平行移動を直接使う。
指定値の適合式は解の存在判定で使う。非空な解集合への作用には二つの解条件で足りる。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Specified

section
variable {Λ : Type v} [CommRing Λ] (C : CochainComplex (ModuleCat.{u} Λ) ℤ)

/-- 定理16.20 の非負性から得る次数 0 の同型。直前の項が零なので閉元は類で決まる。 -/
def zeroEquiv (hC : IsZero (C.X (-1))) :
    LinearMap.ker (C.d 0 1).hom ≃ₗ[Λ] C.homology 0 := by
  refine LinearEquiv.ofBijective (classOf C 0) ⟨?_, classOf_surjective C 0⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y, hy⟩ := (classOf_eq_zero_iff C 0 x).mp hx
  haveI : Subsingleton (C.X (0 - 1)) := ModuleCat.isZero_iff_subsingleton.mp hC
  change C.d (-1) 0 y = x.val at hy
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact Subtype.ext hy.symm

/-- 定理16.20 の同型の API。非負性のもとで閉元を定義16.1 の類へ送る。 -/
theorem zeroEquiv_apply (hC : IsZero (C.X (-1))) (x : LinearMap.ker (C.d 0 1).hom) :
    zeroEquiv C hC x = classOf C 0 x := rfl

variable {C} {D : CochainComplex (ModuleCat.{u} Λ) ℤ} (F : C ⟶ D)

/-- 定理16.20 の核の同定に使う判定。比較先の負次数が零なので像の類の零性は
代表元の像で判定できる。 -/
theorem classOf_mem_ker_iff (hD : IsZero (D.X (-1))) (x : LinearMap.ker (C.d 0 1).hom) :
    classOf C 0 x ∈ LinearMap.ker (homologyMap F 0).hom ↔ F.f 0 x.val = 0 := by
  change homologyMap F 0 (classOf C 0 x) = 0 ↔ _
  rw [homologyMap_classOf, ← zeroEquiv_apply D hD, LinearEquiv.map_eq_zero_iff,
    ← mapCocycle_val F 0 x]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- 定理16.20 の作用群の同定。両複体の負次数の零性と類写像の自然性を使う。 -/
def kerEquiv (hC : IsZero (C.X (-1))) (hD : IsZero (D.X (-1))) :
    ↥(LinearMap.ker (C.d 0 1).hom ⊓ LinearMap.ker (F.f 0).hom) ≃ₗ[Λ]
      LinearMap.ker (homologyMap F 0).hom where
  toFun x := ⟨classOf C 0 ⟨x.val, x.property.1⟩, (classOf_mem_ker_iff F hD _).mpr x.property.2⟩
  invFun v :=
    let x := (zeroEquiv C hC).symm v.val
    ⟨x.val, x.property, (classOf_mem_ker_iff F hD x).mp (by
      rw [← zeroEquiv_apply C hC, show zeroEquiv C hC x = v.val from
        LinearEquiv.apply_symm_apply _ _]
      exact v.property)⟩
  left_inv x := by
    apply Subtype.ext
    have hx := (zeroEquiv C hC).symm_apply_apply ⟨x.val, x.property.1⟩
    exact congrArg (fun t : LinearMap.ker (C.d 0 1).hom => t.val) hx
  right_inv v := Subtype.ext ((zeroEquiv C hC).apply_symm_apply v.val)
  map_add' x y := Subtype.ext (map_add (classOf C 0) ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩)
  map_smul' n x := Subtype.ext (map_smul (classOf C 0) n ⟨x.val, x.property.1⟩)

variable (hC : IsZero (C.X (-1))) (hD : IsZero (D.X (-1)))

/-- 定理16.20 の核の同型の API。非負複体で移動量をその類に送る。 -/
theorem kerEquiv_apply (x : ↥(LinearMap.ker (C.d 0 1).hom ⊓ LinearMap.ker (F.f 0).hom)) :
    (kerEquiv F hC hD x).val = classOf C 0 ⟨x.val, x.property.1⟩ := rfl

/-- 定理16.20 の核の逆同型の API。非負性で一意に決まる閉元を取り出す。 -/
theorem kerEquiv_symm_apply (v : LinearMap.ker (homologyMap F 0).hom) :
    ((kerEquiv F hC hD).symm v).val = ((zeroEquiv C hC).symm v.val).val := rfl

end

variable {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (F : C ⟶ D)
  (z : LinearMap.ker (C.d 1 2).hom) (b : D.X 0)

/-- 定理16.20 の平行移動。二つの核への所属から両方の指定式が保たれる。 -/
private def translate (v : ↥(LinearMap.ker (C.d 0 1).hom ⊓ LinearMap.ker (F.f 0).hom))
    (a : Solutions F z b) : Solutions F z b :=
  ⟨v.val + a.val, by rw [map_add, show C.d 0 1 v.val = 0 from v.property.1, zero_add, a.property.1],
    by rw [map_add, show F.f 0 v.val = 0 from v.property.2, zero_add, a.property.2]⟩

/-- 定理16.20 の移動量。二つの指定解は微分と比較の像がともに等しい。 -/
private def difference (a a' : Solutions F z b) :
    ↥(LinearMap.ker (C.d 0 1).hom ⊓ LinearMap.ker (F.f 0).hom) :=
  ⟨a.val - a'.val, LinearMap.mem_ker.mpr (by
    change C.d 0 1 (a.val - a'.val) = 0
    rw [map_sub, a.property.1, a'.property.1, sub_self]), LinearMap.mem_ker.mpr (by
    change F.f 0 (a.val - a'.val) = 0
    rw [map_sub, a.property.2, a'.property.2, sub_self])⟩

/-- 定理16.20 の全解の主張。非負性と指定解集合の非空性のもとで
比較の誘導射の核が指定解全体に自由かつ推移的に作用する。 -/
def torsor (hC : IsZero (C.X (-1))) (hD : IsZero (D.X (-1)))
    (hne : Nonempty (Solutions F z b)) :
    AddTorsor (LinearMap.ker (homologyMap F 0).hom) (Solutions F z b) where
  nonempty := hne
  vadd v a := translate F z b ((kerEquiv F hC hD).symm v) a
  zero_vadd a := by
    change translate F z b ((kerEquiv F hC hD).symm 0) a = a
    rw [map_zero]
    exact Subtype.ext (zero_add a.val)
  add_vadd v w a := by
    change translate F z b ((kerEquiv F hC hD).symm (v + w)) a = _
    rw [map_add]
    exact Subtype.ext (add_assoc ((kerEquiv F hC hD).symm v).val
      ((kerEquiv F hC hD).symm w).val a.val)
  vsub a a' := kerEquiv F hC hD (difference F z b a a')
  vsub_vadd' a a' := by
    change translate F z b
      ((kerEquiv F hC hD).symm (kerEquiv F hC hD (difference F z b a a'))) a' = a
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (sub_add_cancel a.val a'.val)
  vadd_vsub' v a := by
    apply (kerEquiv F hC hD).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (add_sub_cancel_right ((kerEquiv F hC hD).symm v).val a.val)

variable (hC : IsZero (C.X (-1))) (hD : IsZero (D.X (-1))) (hne : Nonempty (Solutions F z b))

/-- 定理16.20 の作用の API。非空な指定解集合で核の類の代表を加える。 -/
theorem torsor_vadd_val (v : LinearMap.ker (homologyMap F 0).hom) (a : Solutions F z b) :
    ((torsor F z b hC hD hne).vadd v a).val = ((kerEquiv F hC hD).symm v).val + a.val := rfl

/-- 例16.21 で使う定理16.20 の作用の API。二つの核の交わりの元から作った類の作用を
非空な指定解集合の座標で計算する。 -/
theorem torsor_vadd_kerEquiv_val
    (v : ↥(LinearMap.ker (C.d 0 1).hom ⊓ LinearMap.ker (F.f 0).hom)) (a : Solutions F z b) :
    ((torsor F z b hC hD hne).vadd (kerEquiv F hC hD v) a).val = v.val + a.val := by
  rw [torsor_vadd_val, LinearEquiv.symm_apply_apply]

/-- 定理16.20 の差の API。非空な指定解集合で二解の差から移動量の代表を読む。 -/
theorem torsor_vsub_val (a a' : Solutions F z b) :
    ((kerEquiv F hC hD).symm ((torsor F z b hC hD hne).vsub a a')).val = a.val - a'.val := by
  change ((kerEquiv F hC hD).symm (kerEquiv F hC hD (difference F z b a a'))).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end SHIGURE.Diagnostic.Specified
