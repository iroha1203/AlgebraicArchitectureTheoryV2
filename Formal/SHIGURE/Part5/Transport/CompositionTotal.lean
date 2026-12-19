import Formal.SHIGURE.Part5.Transport.CompositionTransport

/-!
# 定理14.10　記録の合成と全体圏の状態写像

## Implementation notes

設定7.1 の全体圏で、合成記録の意味射から底射と状態写像を読む。
経路族では中間同定にも底射と状態写像があるので、第二の変更に
中間同定を前合成してから第一の底射で引き戻す。中間対象が一致し、
同定が恒等のときは全体圏の単位律を先に使う。擬関手の単位比較を
恒等と仮定すると、設定7.1 の一般性が失われるためである。

設定14.9 の意味関手の像では、底射の一致に沿って状態写像の終域を
同定する。この等式は関手の合成保存から得られ、底圏を固定する
条件も、関手が引き戻しを厳密に保存する条件も要らない。
-/

open CategoryTheory SHIGURE.SemanticChanges
universe u v i k i' k' j h w z
noncomputable section
namespace SHIGURE.Transport.Composition

variable {C : Type u} [Groupoid.{v} C] {A : Type i} [Category.{k} A]
    {B : Type i'} [Category.{k'} B] {J : Type j} [Category.{h} J]
    {T : TheorySemantics.{j,h,w,z} J}

/-- 定理14.10 証明2。設定14.9 の意味関手は中間同定も含めた合成を保つ。 -/
theorem map_composite (Φ : C ⥤ ChangeGroupoid A) (F : A ⥤ B) (x : Pair Φ) :
    F.map (composite Φ x) =
      F.map (Φ.obj x.fst).of.hom ≫ F.map x.iso.hom.iso.hom ≫ F.map (Φ.obj x.snd).of.hom := by
  change F.map ((Φ.obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫ (Φ.obj x.snd).of.hom) = _
  rw [F.map_comp, F.map_comp]

/-- 定理14.10 の経路族で、設定7.1 の射影はつなぎ目の底射を保持する。 -/
theorem composite_base (Φ : C ⥤ ChangeGroupoid (TotalCategory T)) (x : Pair Φ) :
    (composite Φ x).base =
      (Φ.obj x.fst).of.hom.base ≫ x.iso.hom.iso.hom.base ≫ (Φ.obj x.snd).of.hom.base := rfl

/-- 定理14.10 証明2。設定7.1 の二つの合成比較を挿入した状態写像。 -/
theorem composite_state (Φ : C ⥤ ChangeGroupoid (TotalCategory T)) (x : Pair Φ) :
    let f := (Φ.obj x.fst).of.hom
    let e := x.iso.hom.iso.hom
    let g := (Φ.obj x.snd).of.hom
    let Z := (Φ.obj x.snd).of.right
    totalState T (composite Φ x) =
      f.fiber ≫ (T.map f.base.op.toLoc).toFunctor.map
        (e.fiber ≫ (T.map e.base.op.toLoc).toFunctor.map g.fiber ≫
          (T.mapComp g.base.op.toLoc e.base.op.toLoc).inv.toNatTrans.app Z.fiber) ≫
        (T.mapComp (e.base ≫ g.base).op.toLoc f.base.op.toLoc).inv.toNatTrans.app Z.fiber :=
  totalState_comp T (Φ.obj x.fst).of.hom (x.iso.hom.iso.hom ≫ (Φ.obj x.snd).of.hom)

/-- 定理14.10 の意味関手の像を設定7.1 の底圏に射影した合成式。 -/
theorem map_composite_base (Φ : C ⥤ ChangeGroupoid A) (F : A ⥤ TotalCategory T) (x : Pair Φ) :
    (F.map (composite Φ x)).base =
      (F.map (Φ.obj x.fst).of.hom).base ≫ (F.map x.iso.hom.iso.hom).base ≫
        (F.map (Φ.obj x.snd).of.hom).base :=
  congrArg (Pseudofunctor.CoGrothendieck.forget T).map (map_composite Φ F x)

/-- 定理14.10 証明2。設定14.9 の意味関手の像における状態写像を、
輸送先の引き戻しと合成比較から計算する。 -/
theorem map_composite_state (Φ : C ⥤ ChangeGroupoid A) (F : A ⥤ TotalCategory T) (x : Pair Φ) :
    let f := F.map (Φ.obj x.fst).of.hom
    let e := F.map x.iso.hom.iso.hom
    let g := F.map (Φ.obj x.snd).of.hom
    let Z := F.obj (Φ.obj x.snd).of.right
    totalState T (F.map (composite Φ x)) =
      (f.fiber ≫ (T.map f.base.op.toLoc).toFunctor.map
        (e.fiber ≫ (T.map e.base.op.toLoc).toFunctor.map g.fiber ≫
          (T.mapComp g.base.op.toLoc e.base.op.toLoc).inv.toNatTrans.app Z.fiber) ≫
        (T.mapComp (e.base ≫ g.base).op.toLoc f.base.op.toLoc).inv.toNatTrans.app Z.fiber) ≫
      eqToHom (by rw [map_composite_base Φ F x]; rfl) :=
  Pseudofunctor.CoGrothendieck.Hom.congr (map_composite Φ F x)

/-- 定理14.10 証明2 の意味射の対。中間対象が共通のとき、式(7.2) の
同定に恒等を選んで、任意の二射を同じ経路族の表示に入れる。 -/
def strictPair {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) : Pair (𝟭 (ChangeGroupoid A)) :=
  ⟨change A f, change A g, Core.isoMk (Iso.refl Y)⟩

/-- 定理14.10 の `strictPair` で中間同定を消す全体圏にも有効な単位律。 -/
theorem composite_strictPair {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    composite (𝟭 _) (strictPair f g) = f ≫ g := by
  change f ≫ 𝟙 Y ≫ g = f ≫ g
  rw [Category.id_comp]

/-- 定理14.10 証明2 の底射は、設定7.1 の二射の底射の合成となる。 -/
theorem strictPair_base {X Y Z : TotalCategory T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (composite (𝟭 _) (strictPair f g)).base = f.base ≫ g.base :=
  congrArg (Pseudofunctor.CoGrothendieck.forget T).map (composite_strictPair f g)

/-- 定理14.10 証明2 の二射の式。設定7.1 の比較 κ は引き戻しの後に作用する。 -/
theorem strictPair_state {X Y Z : TotalCategory T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalState T (composite (𝟭 _) (strictPair f g)) =
      (f.fiber ≫ (T.map f.base.op.toLoc).toFunctor.map g.fiber ≫
        (T.mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app Z.fiber) ≫
      eqToHom (by rw [strictPair_base f g]; rfl) :=
  Pseudofunctor.CoGrothendieck.Hom.congr (composite_strictPair f g)

/-- 定理14.10 証明2 の二射の合成保存を `strictPair` の実際の像で読む。 -/
theorem map_composite_strictPair (F : A ⥤ B) {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (composite (𝟭 _) (strictPair f g)) = F.map f ≫ F.map g :=
  (congrArg F.map (composite_strictPair f g)).trans (F.map_comp f g)

/-- 定理14.10 の二射の像の底射を輸送先の設定7.1 の射影で計算する。 -/
theorem map_strictPair_base (F : A ⥤ TotalCategory T) {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (F.map (composite (𝟭 _) (strictPair f g))).base = (F.map f).base ≫ (F.map g).base :=
  congrArg (Pseudofunctor.CoGrothendieck.forget T).map (map_composite_strictPair F f g)

/-- 定理14.10 証明2 の二射を設定14.9 の関手で送ったときの状態写像。
底射の同定は `map_strictPair_base` から得る。 -/
theorem map_strictPair_state (F : A ⥤ TotalCategory T) {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalState T (F.map (composite (𝟭 _) (strictPair f g))) =
      ((F.map f).fiber ≫ (T.map (F.map f).base.op.toLoc).toFunctor.map (F.map g).fiber ≫
        (T.mapComp (F.map g).base.op.toLoc (F.map f).base.op.toLoc).inv.toNatTrans.app
          (F.obj Z).fiber) ≫
      eqToHom (by rw [map_strictPair_base F f g]; rfl) :=
  Pseudofunctor.CoGrothendieck.Hom.congr (map_composite_strictPair F f g)

end SHIGURE.Transport.Composition
