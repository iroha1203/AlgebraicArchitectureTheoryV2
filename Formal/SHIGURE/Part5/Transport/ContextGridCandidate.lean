import Formal.SHIGURE.Part5.Transport.ContextAlong

/-!
# 定理14.10　閉式の各節と生成候補の比較

## Implementation notes

定義8.1 の閉式では同じ規則が何度も現れうるため、根からの位置で各節を指定する。
位置の輸送と候補の評価はどちらも規則の写像と可換する。その等式を両端に挿入し、
中央には設定14.9(4) の指定比較を使う。二経路の値の等しさや比較の一意性は要らない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {D D' : RuleData.{u,v} S}

/-- 定義8.1 の閉式で規則を適用した一つの位置。規則名を添字にしてパラメータの型を保つ。 -/
inductive RuleNode {S : RuleShape.{u}} {D : RuleData.{u,v} S} :
    {i : S.TypeName} → RuleExpr D i → S.Rule → Type (max u v) where
  /-- 根での適用。零項規則も含む。 -/
  | root (r : S.Rule) (p : D.Parameter r)
      (args : (j : Fin (S.arity r)) → RuleExpr D (S.inputType r j)) :
      RuleNode (.app r p args) r
  /-- 第 j 引数の中での適用。 -/
  | child (r : S.Rule) (p : D.Parameter r)
      (args : (j : Fin (S.arity r)) → RuleExpr D (S.inputType r j))
      (j : Fin (S.arity r)) {s : S.Rule}
      (n : RuleNode (args j) s) : RuleNode (.app r p args) s

namespace RuleNode

variable {i : S.TypeName} {t : RuleExpr D i} {s : S.Rule}

/-- 位置から実際にその節にあるパラメータを読み取る。 -/
def parameter (n : RuleNode t s) : D.Parameter s := by
  induction n with
  | root _ p _ => exact p
  | child _ _ _ _ _ ih => exact ih

/-- 同記号輸送後の閉式で対応する位置を取る。 -/
def map (θ : RuleMap D D') (n : RuleNode t s) : RuleNode (θ.expression t) s := by
  induction n with
  | root r p args =>
    exact .root r (θ.onParameter r p) (fun j => θ.expression (args j))
  | child r p args j _ ih =>
    exact .child r (θ.onParameter r p) (fun k => θ.expression (args k)) j ih

/-- 定理14.10 第4段階。葉から辿った位置でパラメータの輸送式を得る。 -/
theorem parameter_map (θ : RuleMap D D') (n : RuleNode t s) :
    (n.map θ).parameter = θ.onParameter s n.parameter := by
  induction n with
  | root => rfl
  | child _ _ _ _ _ ih => exact ih

end RuleNode

namespace Exchange

variable {B : Type b} [Category.{h} B] {X Y : B → Type v}
    [∀ a, Groupoid.{w} (X a)] [∀ a, Groupoid.{w} (Y a)]
    {L : ∀ {a b : B}, (a ⟶ b) → X a ⥤ X b} {M : ∀ {a b : B}, (a ⟶ b) → Y a ⥤ Y b}
    {U : Along (X := X) L} {V : Along (X := Y) M} {r : ∀ a, X a ⥤ Y a}
    (E : Exchange U V r) {a b c : B}

/-- 各節のパラメータと候補の評価に共通の、二経路の計算結果の比較。 -/
def evaluated (f : a ⟶ b) (x : X a) {s t : Y b}
    (l : s = (r b).obj ((L f).obj x)) (k : t = (M f).obj ((r a).obj x)) : s ≅ t :=
  eqToIso l ≪≫ (E.η f).app x ≪≫ eqToIso k.symm

/-- 計算結果の表示を戻せば、全記録にも使う指定比較そのものになる。 -/
theorem evaluated_hom (f : a ⟶ b) (x : X a) {s t : Y b}
    (l : s = (r b).obj ((L f).obj x)) (k : t = (M f).obj ((r a).obj x)) :
    eqToHom l.symm ≫ (E.evaluated f x l k).hom ≫ eqToHom k = (E.η f).hom.app x := by
  subst s t
  simp [evaluated]

/-- 単位制限を含む二経路の計算結果に対する設定14.9(4) の単位式。 -/
theorem evaluated_one (x : X a) {s t : Y a}
    (l : s = (r a).obj ((L (𝟙 a)).obj x)) (k : t = (M (𝟙 a)).obj ((r a).obj x)) :
    (eqToHom l.symm ≫ (E.evaluated (𝟙 a) x l k).hom ≫ eqToHom k) ≫
      (V.unit a).hom.app ((r a).obj x) = (r a).map ((U.unit a).hom.app x) := by
  rw [E.evaluated_hom, E.one]

/-- 設定14.9(4) の合成式。二段目の入力 y は一段目の実際の計算結果を使える。 -/
theorem evaluated_two (f : a ⟶ b) (g : b ⟶ c) (x : X a) (y : X b) (e : y = (L f).obj x)
    {s t : Y c} (l : s = (r c).obj ((L (f ≫ g)).obj x)) (k : t = (M (f ≫ g)).obj ((r a).obj x))
    {s₁ t₁ : Y b} (l₁ : s₁ = (r b).obj ((L f).obj x)) (k₁ : t₁ = (M f).obj ((r a).obj x))
    {s₂ t₂ : Y c} (l₂ : s₂ = (r c).obj ((L g).obj y)) (k₂ : t₂ = (M g).obj ((r b).obj y)) :
    (eqToHom l.symm ≫ (E.evaluated (f ≫ g) x l k).hom ≫ eqToHom k) ≫
      (V.comp f g).hom.app ((r a).obj x) =
    (r c).map ((U.comp f g).hom.app x) ≫
      eqToHom (congrArg (r c).obj (congrArg (L g).obj e.symm)) ≫
      (eqToHom l₂.symm ≫ (E.evaluated g y l₂ k₂).hom ≫ eqToHom k₂) ≫
      eqToHom (congrArg (M g).obj (congrArg (r b).obj e)) ≫
      (M g).map (eqToHom l₁.symm ≫ (E.evaluated f x l₁ k₁).hom ≫ eqToHom k₁) := by
  subst y
  rw [E.evaluated_hom, E.evaluated_hom, E.evaluated_hom, E.two]
  simp only [eqToHom_refl,Category.id_comp]

end Exchange

namespace Grid

variable {B : Type b} [Category.{h} B] {W : Witness S}
    {R R' : B → RuleData.{u,v} S}
    [∀ a i, Groupoid.{w} ((R a).Data i)] [∀ a i, Groupoid.{w} ((R' a).Data i)]
    [∀ a i, Groupoid.{w} ((R a).Parameter i)] [∀ a i, Groupoid.{w} ((R' a).Parameter i)]
    {H : ∀ a, Rules.{u,v,w,z} (R a) W} {H' : ∀ a, Rules.{u,v,w,z} (R' a) W}
    {U : Vertical H} {V : Vertical H'} (G : Grid U V)
    {a b : B} (f : a ⟶ b) {i : S.TypeName}

/-- 定理14.10 第4段階。二つの輸送後の閉式の対応する節を指定比較で結ぶ。 -/
def parameter {t : RuleExpr (R a) i} {s : S.Rule} (n : RuleNode t s) :
    ((n.map (U.step f).θ).map (G.across b).θ).parameter ≅
      ((n.map (G.across a).θ).map (V.step f).θ).parameter :=
  (G.params s).evaluated f n.parameter
    (((n.map (U.step f).θ).parameter_map (G.across b).θ).trans
      (congrArg ((G.across b).θ.onParameter s) (n.parameter_map (U.step f).θ)))
    (((n.map (G.across a).θ).parameter_map (V.step f).θ).trans
      (congrArg ((V.step f).θ.onParameter s) (n.parameter_map (G.across a).θ)))

/-- 定理14.10 第4段階。両経路で適用域を保って得た候補の評価を各型の比較で結ぶ。 -/
def candidate (t : RuleCandidate (R a) i) :
    ((G.across b).θ.candidate ((U.step f).θ.candidate t)).eval ≅
      ((V.step f).θ.candidate ((G.across a).θ.candidate t)).eval :=
  (G.types i).evaluated f t.eval
    (((G.across b).θ.eval_candidate ((U.step f).θ.candidate t)).trans
      (congrArg ((G.across b).θ.onData i) ((U.step f).θ.eval_candidate t)))
    (((V.step f).θ.eval_candidate ((G.across a).θ.candidate t)).trans
      (congrArg ((V.step f).θ.onData i) ((G.across a).θ.eval_candidate t)))

end Grid
end SHIGURE.Transport.Solution
