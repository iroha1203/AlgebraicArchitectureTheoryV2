import Formal.SHIGURE.Part5.Transport.ContextLifts

/-!
# 設定14.9(4)　型とパラメータの単位・合成比較

## Implementation notes

第8章の RuleRecordTransport と同方向の原始比較を各型で与える。
許容条件の保存は縦辺の規則から取り出す。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe b h u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

/-- 一つの型に関する縦方向の擬関手の構造。 -/
structure Along {B : Type b} [Category.{h} B] {X : B → Type v}
    [∀ a, Groupoid.{w} (X a)] (map : ∀ {a b : B}, (a ⟶ b) → X a ⥤ X b) where
  /-- 単位比較。 -/
  unit (a : B) : map (𝟙 a) ≅ 𝟭 (X a)
  /-- 合成比較。 -/
  comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : map (f ≫ g) ≅ map f ⋙ map g
  /-- 左単位の整合。 -/
  left_triangle {a b : B} (f : a ⟶ b) (x) :
    (comp (𝟙 a) f).hom.app x ≫ (map f).map ((unit a).hom.app x) =
      eqToHom (congrArg (fun k : a ⟶ b => (map k).obj x) (Category.id_comp f))
  /-- 右単位の整合。 -/
  right_triangle {a b : B} (f : a ⟶ b) (x) :
    (comp f (𝟙 b)).hom.app x ≫ (unit b).hom.app ((map f).obj x) =
      eqToHom (congrArg (fun k : a ⟶ b => (map k).obj x) (Category.comp_id f))
  /-- 三段の整合。 -/
  pentagon {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x) :
    (comp (f ≫ g) k).hom.app x ≫ (map k).map ((comp f g).hom.app x) =
      eqToHom (congrArg (fun m : a ⟶ d => (map m).obj x) (Category.assoc f g k)) ≫
        (comp f (g ≫ k)).hom.app x ≫ (comp g k).hom.app ((map f).obj x)

/-- 一つの型上で宣言制限・係数変更と横辺を交換する比較。 -/
structure Exchange {B : Type b} [Category.{h} B] {X Y : B → Type v}
    [∀ a, Groupoid.{w} (X a)] [∀ a, Groupoid.{w} (Y a)]
    {L : ∀ {a b : B}, (a ⟶ b) → X a ⥤ X b} {M : ∀ {a b : B}, (a ⟶ b) → Y a ⥤ Y b}
    (U : Along (X := X) L) (V : Along (X := Y) M) (r : ∀ a, X a ⥤ Y a) where
  /-- 二経路の比較を全対象と全射で指定する。 -/
  η : ∀ {a b : B} (f : a ⟶ b), L f ⋙ r b ≅ r a ⋙ M f
  /-- 単位の比較と整合。 -/
  one : ∀ a (x : X a), (η (𝟙 a)).hom.app x ≫ (V.unit a).hom.app ((r a).obj x) =
    (r a).map ((U.unit a).hom.app x)
  /-- 合成の比較と整合。 -/
  two : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : X a),
    (η (f ≫ g)).hom.app x ≫ (V.comp f g).hom.app ((r a).obj x) =
      (r c).map ((U.comp f g).hom.app x) ≫ (η g).hom.app ((L f).obj x) ≫
        (M g).map ((η f).hom.app x)

variable {B : Type b} [Category.{h} B] {S : RuleShape.{u}} {W : Witness S}
    {R R' : B → RuleData.{u,v} S}
    [∀ a i, Groupoid.{w} ((R a).Data i)] [∀ a i, Groupoid.{w} ((R' a).Data i)]
    [∀ a i, Groupoid.{w} ((R a).Parameter i)] [∀ a i, Groupoid.{w} ((R' a).Parameter i)]
    {H : ∀ a, Rules.{u,v,w,z} (R a) W} {H' : ∀ a, Rules.{u,v,w,z} (R' a) W}

/-- 各底の射に規則の作用を指定し、その各型で縦の比較を取る。 -/
structure Vertical (H : ∀ a, Rules.{u,v,w,z} (R a) W) where
  /-- 縦の規則の作用。 -/
  step : ∀ {a b : B}, (a ⟶ b) → LiftReading (H a) (H b)
  /-- 型の単位、合成とその整合。 -/
  types : ∀ i, Along (X := fun a => (R a).Data i) (fun f => ((step f).types i).act)
  /-- パラメータの単位、合成とその整合。 -/
  params : ∀ i, Along (X := fun a => (R a).Parameter i) (fun f => ((step f).params i).act)

/-- 第8章の全記録の輸送への制限。 -/
def Vertical.records (U : Vertical H) :
    RuleRecordTransport (R := R) (fun a => (H a).Q) where
  map f := (U.step f).read.raw
  preserves f _ hx := (U.step f).preserves _ hx
  unit := (U.types S.outputType).unit
  comp := (U.types S.outputType).comp
  left_triangle := (U.types S.outputType).left_triangle
  right_triangle := (U.types S.outputType).right_triangle
  pentagon := (U.types S.outputType).pentagon

/-- 設定14.9(4) で全型の原始比較を同じ四辺に沿って与える。 -/
structure Grid (U : Vertical H) (V : Vertical H') where
  /-- 横の規則の作用。 -/
  across : ∀ a, LiftReading (H a) (H' a)
  /-- 原始型の比較。 -/
  types : ∀ i, Exchange (U.types i) (V.types i) (fun a => ((across a).types i).act)
  /-- 規則パラメータの比較。 -/
  params : ∀ i, Exchange (U.params i) (V.params i) (fun a => ((across a).params i).act)

end SHIGURE.Transport.Solution
