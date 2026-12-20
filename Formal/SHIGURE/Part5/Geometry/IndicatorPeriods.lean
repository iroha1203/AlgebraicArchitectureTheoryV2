import Formal.SHIGURE.Part5.Geometry.IndicatorIntegral
import Formal.SHIGURE.Part5.Geometry.IndicatorFull

/-!
# 補題D.2　値ごとの一周和による一次コホモロジーの表示

## Implementation notes

全支持の値では三角形が見えるため、周期写像の定義域を定義16.1 の閉元に取る。
全支持の値での積分には閉元条件を使い、他の値には符号つき一周和の消滅判定を使う。
各値の商を個別に移送する代わりに、閉元からの二つの全射の核を比較して
診断複体の一次コホモロジーを直接同定する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {W : Type*} (a : Source r → W) (Λ : Type*) [CommRing Λ]

/-- 補題D.2 の評価値の族 `a` と任意の診断係数環に対し、全支持と異なり
全閉路が見える各値で、定義16.1 の閉元の一周和を取る線形写像。 -/
def periods : LinearMap.ker (((diagram a).complex Λ).d 1 (1+1)).hom →ₗ[Λ]
    ({i // Active a i} → Λ) where
  toFun z i := period a Λ i.val i.property (z.val i.val)
  map_add' x y := funext fun i => map_add (period a Λ i.val i.property) (x.val i.val) (y.val i.val)
  map_smul' c x := funext fun i => map_smul (period a Λ i.val i.property) c (x.val i.val)

/-- 補題D.2 の `periods` の座標公式。各ラベルの条件から一周和が定まる。 -/
theorem periods_apply (z : LinearMap.ker (((diagram a).complex Λ).d 1 (1+1)).hom)
    (i : {i // Active a i}) :
    periods a Λ z i = period a Λ i.val i.property (z.val i.val) := rfl

/-- 補題D.2 の一周和の全射性。全閉路だけが見える値では面がなく、
他の値には零を置けるため、任意の診断係数環で原像を閉元に取れる。 -/
theorem periods_surjective : Function.Surjective (periods a Λ) := by
  classical
  intro y
  have lift (i : {i // Active a i}) := period_surjective a Λ i.val i.property (y i)
  choose u hu using lift
  let z : Family.C1 (diagram a).visible Λ :=
    fun i => if p : Active a i then u ⟨i, p⟩ else 0
  refine ⟨⟨z, ?_⟩, ?_⟩
  · change Family.d1 (diagram a).visible Λ z = 0
    funext i
    rw [Family.d1_apply]
    by_cases p : Active a i
    · funext f
      exact ((isEmpty_visible_faces a i p.1).false f).elim
    · change ((diagram a).visible i).d1 Λ (z i) = 0
      simp only [z, dif_neg p, map_zero]
  · funext i
    change period a Λ i.val i.property (z i.val) = y i
    simpa only [z, dif_pos i.property] using hu i

/-- 補題D.2 の一周和が消える閉元は各値で原始元を持つ。
全支持の値の三角形条件は複体の第二微分の核から得る。 -/
private theorem primitive_of_periods_eq_zero
    (z : LinearMap.ker (((diagram a).complex Λ).d 1 (1+1)).hom)
    (hz : periods a Λ z = 0) (i : Value a) :
    ∃ x, ((diagram a).visible i).d0 Λ x = z.val i := by
  have h : ∃ x : ((diagram a).visible i).V → Λ, ∀ e,
      x (((diagram a).visible i).t e) - x (((diagram a).visible i).s e) = z.val i e := by
    by_cases hi : i.2.val = a none
    · apply exists_primitive_of_full a i hi
      have closed : Family.d1 (diagram a).visible Λ z.val = 0 := z.property
      intro f
      rw [← Cells.d1_apply]
      exact congrFun (congrFun closed i) f
    · exact (exists_primitive_iff a Λ i hi _).mpr fun p => congrFun hz ⟨i, p⟩
  obtain ⟨x, hx⟩ := h
  exact ⟨x, funext fun e => (Cells.d0_apply _ Λ x e).trans (hx e)⟩

/-- 補題D.2 の核の比較。任意の診断係数環で、閉元の類が消える条件は
全支持と異なって全閉路の見える各値で一周和が消えることに一致する。 -/
theorem ker_classOf :
    (classOf ((diagram a).complex Λ) 1).ker = (periods a Λ).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, classOf_eq_zero_iff]
  change z.val ∈ LinearMap.range (Family.d0 (diagram a).visible Λ) ↔ periods a Λ z = 0
  constructor
  · rintro ⟨x, hx⟩
    funext i
    rw [periods_apply, ← hx, Family.d0_apply]
    refine (exists_primitive_iff a Λ i.val i.property.1 _).mp ⟨x i.val, ?_⟩ i.property
    exact fun e => (Cells.d0_apply _ Λ (x i.val) e).symm
  · intro hz
    choose x hx using primitive_of_periods_eq_zero a Λ z hz
    exact ⟨x, funext hx⟩

/-- 補題D.2 の評価後の一次コホモロジー。任意の診断係数環で、
全支持の値を除いた全閉路のラベルに一つずつ座標を持つ。 -/
def periodEquiv : (diagram a).H Λ 1 ≃ₗ[Λ] ({i // Active a i} → Λ) :=
  ((classOf ((diagram a).complex Λ) 1).quotKerEquivOfSurjective
    (classOf_surjective _ _)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_classOf a Λ)).trans
        ((periods a Λ).quotKerEquivOfSurjective (periods_surjective a Λ)))

/-- 補題D.2 の `periodEquiv` は閉元の代表の一周和を各座標に返す。 -/
theorem periodEquiv_apply (z : LinearMap.ker (((diagram a).complex Λ).d 1 (1+1)).hom) :
    periodEquiv a Λ (classOf ((diagram a).complex Λ) 1 z) = periods a Λ z := by
  let e := (classOf ((diagram a).complex Λ) 1).quotKerEquivOfSurjective (classOf_surjective _ _)
  have h : e.symm (classOf ((diagram a).complex Λ) 1 z) = Submodule.Quotient.mk z :=
    e.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  rw [periodEquiv, LinearEquiv.trans_apply, h, LinearEquiv.trans_apply]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

end SHIGURE.Diagnostic.Indicator
