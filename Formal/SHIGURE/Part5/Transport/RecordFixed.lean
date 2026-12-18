import Formal.SHIGURE.Part5.Transport.RecordWitness

/-!
# 系14.5a　固定部分図式の同定と射影による因子の保存

## Implementation notes

部分図式を指定する関手に沿って制限する。頂点の集合だけを選ぶと、残す辺や経路を
指定できない。固定部分との同定は同じ底のファイバーに値を取る自然同型とする。
この同定を輸送することで、固定部分上の比較射が指定された射に一致するという
条件を、標準射による因子分解の前後で比較できる。

witness を全て忘れる制限と、一部を残す制限を扱う。後者で残す成分の取り出しは
比較射の保存で表し、同じ図式の上で輸送した証人を同型で比較する。
-/

open CategoryTheory CategoryTheory.Functor
universe u v w z i j m n r
noncomputable section
namespace SHIGURE.Transport.Exact

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {J : Type i} [Category.{j} J] {K : Type m} [Category.{n} K]

namespace Diagram

/-- 系14.5a の部分図式への射影。比較の各成分と辺の可換式を同じ添字で制限する。 -/
def restrict (p : E ⥤ B) (ι : K ⥤ J) : Diagram p J ⥤ Diagram p K where
  obj X := ⟨X.base, ι ⋙ X.data⟩
  map f := ⟨f.base, whiskerLeft ι f.map, fun k => f.over (ι.obj k)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 系14.5a で制限した図式の標準同型は、元の標準同型を制限したものである。 -/
theorem restrict_standard (ι : K ⥤ J) (X : Diagram p J) {b : B} {e : X.base ≅ b}
    (F : FiberLift p e) :
    (restrict p ι).mapIso (X.standard F) = ((restrict p ι).obj X).standard F := rfl

/-- 系14.5a の固定図式との同定を、底射が恒等である図式の同型として読む。 -/
def identify (X : Diagram p K) {d : K ⥤ p.Fiber X.base} (a : X.data ≅ d) :
    X ≅ (⟨X.base, d⟩ : Diagram p K) where
  hom := ⟨𝟙 _, whiskerRight a.hom Fiber.fiberInclusion, fun k => (a.hom.app k).property⟩
  inv := ⟨𝟙 _, whiskerRight a.inv Fiber.fiberInclusion, fun k => (a.inv.app k).property⟩
  hom_inv_id := Hom.ext (Category.id_comp _) (isoWhiskerRight a Fiber.fiberInclusion).hom_inv_id
  inv_hom_id := Hom.ext (Category.id_comp _) (isoWhiskerRight a Fiber.fiberInclusion).inv_hom_id

/-- 系14.5a の固定部分の同定。元の同定に輸送関手を作用させると、
記録側と固定図式側の標準射を結ぶ可換正方形が得られる。 -/
theorem standard_identify (X : Diagram p K) {b : B} {e : X.base ≅ b} (F : FiberLift p e)
    {d : K ⥤ p.Fiber X.base} (a : X.data ≅ d) :
    (X.standard F).hom ≫ ((X.move F).identify (isoWhiskerRight a F.functor)).hom =
      (X.identify a).hom ≫ ((⟨X.base, d⟩ : Diagram p K).standard F).hom := by
  refine Hom.ext ((Category.comp_id e.hom).trans (Category.id_comp e.hom).symm) ?_
  exact NatTrans.ext (funext fun k => (F.inclusionIso.hom.naturality (a.hom.app k)).symm)

end Diagram

namespace Record

variable {W : Witnesses.{_,_,r} (Diagram p J)}

/-- 系14.5a で記録から指定した部分図式を取り出す射影。 -/
abbrev subdiagram (W : Witnesses.{_,_,r} (Diagram p J)) (ι : K ⥤ J) : W.Elements ⥤ Diagram p K :=
  W.forget ⋙ Diagram.restrict p ι

variable (ι : K ⥤ J) (X : W.Elements) {b : B} {e : X.fst.base ≅ b} (F : FiberLift p e)
  {Z : W.Elements}

/-- 系14.5a の記録の標準同型を部分図式に射影すると、残った図式の標準同型になる。 -/
theorem subdiagram_standard :
    (subdiagram W ι).mapIso (standard X F) = ((subdiagram W ι).obj X).standard F :=
  Diagram.restrict_standard ι X.fst F

/-- 系14.5a と第11章の塔。記録の因子を射影すると、制限後の標準射に対する
唯一の因子を与える。逆同型を用いた式は任意の後続射に対して成り立つ。 -/
theorem subdiagram_factor {h : X ⟶ Z} {k : move X F ⟶ Z}
    (hk : (standard X F).hom ≫ k = h) :
    (subdiagram W ι).map k =
      (((subdiagram W ι).obj X).standard F).inv ≫ (subdiagram W ι).map h := by
  rw [← hk, Functor.map_comp]
  exact (Iso.inv_hom_id_assoc ((subdiagram W ι).mapIso (standard X F))
    ((subdiagram W ι).map k)).symm

/-- 系14.5a の固定部分付き因子分解。始域・終域の同定を通じて、比較射が
固定部分上で標準射と指定された射 `g` の合成に一致すれば、唯一の因子も
輸送後の同定を通じて `g` に一致する。 -/
theorem factor_fixed {d : K ⥤ p.Fiber X.fst.base} {d' : K ⥤ p.Fiber Z.fst.base}
    (a : ι ⋙ X.fst.data ≅ d) (c : ι ⋙ Z.fst.data ≅ d')
    (g : (⟨b, d ⋙ F.functor⟩ : Diagram p K) ⟶ (⟨Z.fst.base, d'⟩ : Diagram p K))
    (h : X ⟶ Z) (v : b ⟶ Z.fst.base) (hv : (projection W).map h = e.hom ≫ v)
    (fixed : (subdiagram W ι).map h ≫ (((subdiagram W ι).obj Z).identify c).hom =
      (((subdiagram W ι).obj X).identify a).hom ≫
        ((⟨X.fst.base, d⟩ : Diagram p K).standard F).hom ≫ g) :
    ∃! k : move X F ⟶ Z, (projection W).map k = v ∧ (standard X F).hom ≫ k = h ∧
      (subdiagram W ι).map k ≫ (((subdiagram W ι).obj Z).identify c).hom =
        (((subdiagram W ι).obj (move X F)).identify (isoWhiskerRight a F.functor)).hom ≫ g := by
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := (tower X F).2.2.factor h v hv
  refine ⟨k, ⟨hk, hk', ?_⟩, fun l hl => hu l ⟨hl.1, hl.2.1⟩⟩
  apply (cancel_epi (((subdiagram W ι).obj X).standard F).hom).mp
  rw [← hk', Functor.map_comp, Category.assoc, ← Category.assoc _ _ g] at fixed
  rw [← Category.assoc _ _ g]
  exact fixed.trans (congrArg (fun u => u ≫ g)
    (Diagram.standard_identify ((subdiagram W ι).obj X) F a).symm)

variable {V : Witnesses.{_,_,r} (Diagram p K)}

/-- 指定した証人だけを取り出す。比較射は残った証人を保つ。 -/
structure Keep (W : Witnesses.{_,_,r} (Diagram p J)) (ι : K ⥤ J)
    (V : Witnesses.{_,_,r} (Diagram p K)) where
  /-- 各図式で残す証人。 -/
  app (D : Diagram p J) : W.obj D → V.obj ((Diagram.restrict p ι).obj D)
  /-- 残る部分の比較条件。 -/
  preserves {D E : Diagram p J} {f : D ⟶ E} {x : W.obj D} {y : W.obj E} :
    W.keeps f x y → V.keeps ((Diagram.restrict p ι).map f) (app D x) (app E y)

/-- 証人の一部を残す忘却射影。 -/
def restrict (ι : K ⥤ J) (ρ : Keep W ι V) : W.Elements ⥤ V.Elements where
  obj X := ⟨(subdiagram W ι).obj X, ρ.app X.fst X.snd⟩
  map h := ⟨(subdiagram W ι).map h, ρ.preserves h.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 系14.5a で残る証人を制限後に輸送した結果との同型。 -/
def restrictMove (ι : K ⥤ J) (ρ : Keep W ι V) (X : W.Elements)
    {b : B} {e : X.fst.base ≅ b} (F : FiberLift p e) :
    (restrict ι ρ).obj (move X F) ≅ move ((restrict ι ρ).obj X) F :=
  ((restrict ι ρ).mapIso (standard X F)).symm ≪≫ standard ((restrict ι ρ).obj X) F

/-- 証人の比較を忘れると同じ制限図式の恒等射を得る。 -/
theorem restrictMove_val (ρ : Keep W ι V) :
    (restrictMove ι ρ X F).hom.val = 𝟙 ((subdiagram W ι).obj (move X F)) :=
  (((subdiagram W ι).obj X).standard F).inv_hom_id

/-- 系14.5a の標準同型は、残る証人の同定を通じて制限後の標準同型になる。 -/
theorem restrict_standard (ρ : Keep W ι V) :
    (restrict ι ρ).mapIso (standard X F) ≪≫ restrictMove ι ρ X F =
      standard ((restrict ι ρ).obj X) F := by
  apply Iso.ext
  exact Iso.hom_inv_id_assoc ((restrict ι ρ).mapIso (standard X F)) _

/-- 系14.5a と第11章の塔。witness を一部残した記録でも、元の因子を制限した射と
制限した比較射から標準同型の逆射で求めた因子が一致する。 -/
theorem restrict_factor (ρ : Keep W ι V) {h : X ⟶ Z} {k : move X F ⟶ Z}
    (hk : (standard X F).hom ≫ k = h) :
    (restrictMove ι ρ X F).inv ≫ (restrict ι ρ).map k =
      (standard ((restrict ι ρ).obj X) F).inv ≫ (restrict ι ρ).map h := by
  apply (cancel_epi (standard ((restrict ι ρ).obj X) F).hom).mp
  rw [Iso.hom_inv_id_assoc, ← restrict_standard ι X F ρ, Iso.trans_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.mapIso_hom, ← Functor.map_comp, hk]

end Record
end SHIGURE.Transport.Exact
