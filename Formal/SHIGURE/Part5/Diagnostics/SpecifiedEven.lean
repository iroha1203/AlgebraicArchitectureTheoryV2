import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTest
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTorsor

/-!
# 例16.21　倍写像の二つの指定解と核の作用

## Implementation notes

次数 0 で閉じる条件から頂点の値が一致する。両端に同じ偶数を置き、
定理16.20 の `kerEquiv` でその類を取ると、比較の核の元をすべて得る。
整数加群の構造は部分加群からの制限と加法群の整数倍の二通りで推論される。
両者の定義上の一致に依存しないよう、一般の可換環で加法同型を取り出し、
合成後に `AddEquiv.toIntLinearEquiv` を使う。
二点の置換から作用を定義すると比較の誘導射との関係が別途必要になるため、
定理16.20 の作用をこの同型に沿って移し、置換の式を導く。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
namespace SHIGURE.Diagnostic.Specified.Edge

/-- 例16.21 の指定値 (2,2) の第二の解。両端が等しく、3 の倍は 2 になる。 -/
def threes : Solutions (compare twice) 0 (2,2) :=
  ⟨(3,3), by rw [d_zero, sub_self]; rfl, by rw [compare_zero]; rfl⟩

/-- 例16.21 の指定値 (1,1) に対する不能性。比較の第一成分だけで矛盾が出る。 -/
theorem odd_impossible : IsEmpty (Solutions (compare twice) 0 (1,1)) := by
  constructor
  intro a
  have h : ∀ x : ZMod 4, twice x ≠ 1 := by decide
  exact h a.val.1 (congrArg Prod.fst a.property.2)

/-- 例16.21 の核の計算で使う係数写像。剰余類の代表を倍にして 4 を法とする。 -/
private def shift : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun t : ZMod 2 => (2 : ZMod 4) * t.val
      map_zero' := by decide
      map_add' := by decide }

/-- 例16.21 の移動量。定数対は閉じており、偶数の倍は零なので両方の核に入る。 -/
private def shiftPair : ZMod 2 →ₗ[ℤ]
    ↥(LinearMap.ker ((complex (ZMod 4)).d 0 1).hom ⊓ LinearMap.ker ((compare twice).f 0).hom) :=
  (shift.prod shift).codRestrict _ fun t => by
    constructor
    · change (complex (ZMod 4)).d 0 1 (shift t, shift t) = 0
      rw [d_zero, sub_self]
    · change (compare twice).f 0 (shift t, shift t) = 0
      have h : ∀ u, twice (shift u) = 0 := by decide
      rw [compare_zero, h]
      rfl

/-- 例16.21 の `shiftPair` の全単射性。閉性で両端が等しく、比較の核で左端は偶数。 -/
private theorem shiftPair_bijective : Function.Bijective shiftPair := by
  constructor
  · intro x y h
    have hinj : ∀ s t, shift s = shift t → s = t := by decide
    exact hinj x y (congrArg Prod.fst (congrArg Subtype.val h))
  · rintro ⟨⟨x, y⟩, h⟩
    have hd : (complex (ZMod 4)).d 0 1 (x,y) = 0 := h.1
    rw [d_zero, sub_eq_zero] at hd
    have hf : (compare twice).f 0 (x,y) = 0 := h.2
    have hsurj : ∀ s, twice s = 0 → ∃ t, shift t = s := by decide
    obtain ⟨t, ht⟩ := hsurj x (congrArg Prod.fst hf)
    exact ⟨t, Subtype.ext (Prod.ext ht (ht.trans hd.symm))⟩

/-- 例16.21 の単辺複体で定理16.20 に必要な零性は三項の零延長から従う。 -/
private theorem negOne_isZero : IsZero ((complex (ZMod 4)).X (-1)) :=
  Three.isZero_X (short (ZMod 4)) _ (by decide) (by decide) (by decide)

/-- 例16.21 で使う定理16.20 の加法同型。両複体の次数 −1 の零性のもとで、
移動量の加法群を比較の核と同定する。 -/
private def kerAddEquiv {R : Type} [CommRing R] {C D : CochainComplex (ModuleCat.{0} R) ℤ}
    (F : C ⟶ D) (hC : IsZero (C.X (-1))) (hD : IsZero (D.X (-1))) :
    ↥(LinearMap.ker (C.d 0 1).hom ⊓ LinearMap.ker (F.f 0).hom) ≃+
      LinearMap.ker (homologyMap F 0).hom :=
  (kerEquiv F hC hD).toAddEquiv

/-- 例16.21 の核の同型。単辺複体の負次数の零性を使い、両端の偶数をその類へ送る。 -/
def twiceKerEquiv : ZMod 2 ≃ₗ[ℤ] LinearMap.ker (homologyMap (compare twice) 0).hom :=
  ((LinearEquiv.ofBijective shiftPair shiftPair_bijective).toAddEquiv.trans
    (kerAddEquiv (compare twice) negOne_isZero negOne_isZero)).toIntLinearEquiv

/-- 例16.21 の `twiceKerEquiv` の代表公式。剰余類の代表の倍を両端に置くので閉元になる。 -/
theorem twiceKerEquiv_apply (t : ZMod 2) :
    (twiceKerEquiv t).val = classOf (complex (ZMod 4)) 0
      ⟨((2 : ZMod 4) * t.val, (2 : ZMod 4) * t.val), by
        change (complex (ZMod 4)).d 0 1 _ = 0
        rw [d_zero, sub_self]⟩ :=
  kerEquiv_apply (compare twice) negOne_isZero negOne_isZero (shiftPair t)

/-- 例16.21 で作用群を同定するための補助構成。加法同型で作用と差を逆向きに移す。 -/
private def reindex {G H P : Type} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (T : AddTorsor H P) : AddTorsor G P where
  nonempty := T.nonempty
  vadd g p := T.vadd (e g) p
  zero_vadd p := by
    change T.vadd (e 0) p = p
    rw [map_zero]
    exact T.zero_vadd p
  add_vadd g k p := by
    change T.vadd (e (g + k)) p = _
    rw [map_add]
    exact T.add_vadd (e g) (e k) p
  vsub p q := e.symm (T.vsub p q)
  vsub_vadd' p q := by
    change T.vadd (e (e.symm (T.vsub p q))) q = p
    rw [AddEquiv.apply_symm_apply]
    exact T.vsub_vadd' p q
  vadd_vsub' g p := by
    change e.symm (T.vsub (T.vadd (e g) p) p) = g
    exact (congrArg e.symm (T.vadd_vsub' (e g) p)).trans (e.symm_apply_apply g)

/-- 例16.21 の指定値 (2,2) の全解への単純推移的作用。定理16.20 の非空性は
`ones` で、負次数の零性は三項の零延長で得る。 -/
def evenTorsor : AddTorsor (ZMod 2) (Solutions (compare twice) 0 (2,2)) :=
  reindex twiceKerEquiv.toAddEquiv
    (torsor (compare twice) 0 (2,2) negOne_isZero negOne_isZero ⟨ones⟩)

/-- 例16.21 の `evenTorsor` の作用公式。定理16.20 の核の代表を各頂点で加える。 -/
theorem evenTorsor_vadd_val (t : ZMod 2) (a : Solutions (compare twice) 0 (2,2)) :
    (evenTorsor.vadd t a).val = ((2 : ZMod 4) * t.val + a.val.1, (2 : ZMod 4) * t.val + a.val.2) :=
  torsor_vadd_kerEquiv_val (compare twice) 0 (2,2) negOne_isZero negOne_isZero
    ⟨ones⟩ (shiftPair t) a

/-- 例16.21 の核の非零元は指定値 (2,2) の二解を交換する。 -/
theorem even_swap :
    evenTorsor.vadd 1 ones = threes ∧ evenTorsor.vadd 1 threes = ones := by
  constructor <;> apply Subtype.ext <;> rw [evenTorsor_vadd_val] <;> rfl

/-- 例16.21 の指定値 (2,2) の解はちょうど二つ。単純推移性で任意の解を
`ones` からの移動で書き、その移動量が 0 か 1 かで分類する。 -/
theorem even_solutions :
    ones ≠ threes ∧ ∀ a : Solutions (compare twice) 0 (2,2), a = ones ∨ a = threes := by
  constructor
  · exact fun h => (by decide : (1 : ZMod 4) ≠ 3) (congrArg Prod.fst (congrArg Subtype.val h))
  · intro a
    have ha := evenTorsor.vsub_vadd' a ones
    have cases₂ : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases cases₂ (evenTorsor.vsub a ones) with h | h
    · exact Or.inl (ha.symm.trans (by rw [h, evenTorsor.zero_vadd]))
    · exact Or.inr (ha.symm.trans (by rw [h]; exact even_swap.1))

end SHIGURE.Diagnostic.Specified.Edge
