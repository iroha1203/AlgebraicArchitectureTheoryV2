import Formal.SHIGURE.Part5.Spectral.TestSmooth

/-!
# 定理D.8・16.32　商スタックの標準アトラスは滑らかな試験対象

## Implementation notes

第6章の商アトラスを定める正則 torsor では、同変射は作用による軌道写像である。
積上の自己逆写像 `(g,x) ↦ (g⁻¹,x·g)` を使い、軌道写像を第2射影に帰着する。
第1射影を使うと実現空間自体の滑らかさが必要になる。第2射影はフレーム群の
構造射の基底変更なので、そのような仮定は要らない。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory
open SHIGURE.StackGeometry

noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)

/-- 定理D.8 の右作用の単位則を一般化した点に適用するための積の公式。
試験対象と群は第6章の作用の定義に現れる積の圏から取る。 -/
private theorem lift_unit {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {M Y U : C} [MonObj M] (x : U ⟶ Y) :
    lift x (toUnit U ≫ (MonObj.one : 𝟙_ C ⟶ M)) =
      x ≫ (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ MonObj.one) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- 定理D.8 の軌道写像の補題。式 (6.4) の右作用に備わる結合則と単位則から、
任意の試験対象上で逆元の作用が元の作用を打ち消す。 -/
private theorem act_inv_cancel {U : Over S} (x : U ⟶ X) (g : U ⟶ G.X) :
    lift (lift x g ≫ a.action) (g ≫ GrpObj.inv) ≫ a.action = x := by
  have h := congrArg (fun z => lift (lift x g) (g ≫ GrpObj.inv) ≫ z) a.assoc
  simp only [lift_map_assoc, lift_lift_associator_hom_assoc,
    Category.comp_id, GrpObj.lift_comp_inv_right] at h
  rw [← h, lift_unit, Category.assoc, Category.assoc, a.unit, Category.comp_id]

/-- 定理D.8 の軌道写像の補題。第6章の右作用の法則と群の逆元則を使い、
正則 torsor の二つの射影上で自己逆性を示す。 -/
private theorem orbit_involution :
    let g := fst G.X X
    let x := snd G.X X
    let t := lift (g ≫ GrpObj.inv) (lift x g ≫ a.action)
    t ≫ t = 𝟙 (G.X ⊗ X) := by
  intro g x t
  apply CartesianMonoidalCategory.hom_ext
  · simp only [t, g, Category.assoc, lift_fst, lift_fst_assoc, GrpObj.inv_comp_inv,
      Category.comp_id, Category.id_comp]
  · simp only [t, x, g, Category.assoc, lift_snd, Category.id_comp, comp_lift_assoc,
      lift_fst, act_inv_cancel]

/-- 定理D.8 の標準アトラスを判定する補題。右作用は式 (6.4) に対応し、
群の滑らかさは第6章の `frameGroup_smooth` で得る。 -/
theorem smooth_regularOrbitMap [Smooth G.X.hom] :
    Smooth (regularOrbitMap a (𝟙 X)).left := by
  let g := fst G.X X
  let x := snd G.X X
  let t := lift (g ≫ GrpObj.inv) (lift x g ≫ a.action)
  haveI : IsIso t := ⟨t, orbit_involution a, orbit_involution a⟩
  haveI : IsIso t.left := inferInstanceAs (IsIso ((Over.forget S).map t))
  have e : (regularOrbitMap a (𝟙 X)).left =
      t.left ≫ Limits.pullback.snd G.X.hom X.hom := by
    have hx : regularBaseProjection G X.hom ≫ 𝟙 X = regularBaseProjection G X.hom :=
      Category.comp_id _
    rw [regularOrbitMap, hx]
    exact congrArg (fun f => f.left) (lift_snd (g ≫ GrpObj.inv) (lift x g ≫ a.action)).symm
  rw [e]
  infer_instance

/-- 定理D.8・16.32 の `smooth` に対する補題。`quotientAtlas` を定める
第6章の正則商対象は群の滑らかさのもとで滑らかな試験対象になる。 -/
theorem smooth_atlas [Smooth G.X.hom] :
    smooth a ⟨X.left, regularQuotientObject a (𝟙 X)⟩ :=
  smooth_regularOrbitMap a

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient

/-- 定理D.8・16.32 の基底付き実現空間への引き戻しに使う試験対象。
第6章の有限ソート・固定階数の下で `frameGroup_smooth` が群の滑らかさを与える。 -/
theorem smooth_basedAtlas {k : Type u} [CommRing k] {sig : Signature.{u}}
    (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType] :
    smooth (basedAction P rank)
      ⟨basedScheme P rank, regularQuotientObject (basedAction P rank)
        (𝟙 (Over.mk (basedSchemeBase P rank)))⟩ := by
  haveI := frameGroup_smooth (k := k) (sig := sig) rank
  exact smooth_atlas (basedAction P rank)

end SHIGURE.Diagnostic.Tests
