import Formal.SHIGURE.Part5.Transport.ProtocolBaseStep

/-!
# 構成14.10b　係数変更の比較と辺の制限

## Implementation notes

設定14.9 (4) の標準比較を係数変更関手の自然同型 `δ` として各頂点で読む。
観測先は `O ⋙ F` と `O ⋙ G` で異なるため、同じスライス圏の射を取ると
観測先の比較が失われる。両端に任意の生の状態を許し、観測先の成分も含めて
可換式を示す。`η` と `θ` は輸送した節と比較射を指定する。状態写像と両端の
比較射はこれらの選択に依存しない。印の同定は原始データにだけ課し、
評価の同定はそこから導く。
-/

open CategoryTheory
universe u v w m v' w' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v'} [Category.{w'} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    {F G : C ⥤ D} (δ : F ≅ G)

/-- 構成14.10b の両端で、係数変更の比較を状態の担体に適用する。 -/
def stateIso (A : State O) (a : Paths V) :
    ((states F O).obj A).left.obj a ≅ ((states G O).obj A).left.obj a :=
  δ.app (A.left.obj a)

/-- `stateIso` を係数変更の自然同型の成分として計算する。 -/
theorem stateIso_hom (A : State O) (a : Paths V) :
    (stateIso δ A a).hom = δ.hom.app (A.left.obj a) := rfl

/-- `stateIso` の逆も同じ頂点での係数変更の逆比較である。 -/
theorem stateIso_inv (A : State O) (a : Paths V) :
    (stateIso δ A a).inv = δ.inv.app (A.left.obj a) := rfl

/-- `stateIso` は Law の検査前から任意の経路の操作と可換する。 -/
theorem compare_path (A : State O) {a b : Paths V} (e : a ⟶ b) :
    ((states F O).obj A).left.map e ≫ (stateIso δ A b).hom =
      (stateIso δ A a).hom ≫ ((states G O).obj A).left.map e :=
  δ.hom.naturality (A.left.map e)

/-- `stateIso` の観測の正方形では値対象にも標準比較を施す。 -/
theorem compare_obs (A : State O) (a : Paths V) :
    ((states F O).obj A).obs a ≫ δ.hom.app (O.obj a) =
      (stateIso δ A a).hom ≫ ((states G O).obj A).obs a :=
  δ.hom.naturality (A.obs a)

/-- `states` による構造保存写像の輸送と各頂点での比較の自然性。 -/
theorem compare_map {A B : State O} (f : A ⟶ B) (a : Paths V) :
    ((states F O).map f).app a ≫ (stateIso δ B a).hom =
      (stateIso δ A a).hom ≫ ((states G O).map f).app a :=
  δ.hom.naturality (f.app a)

/-- 設定14.9 (4) の固定図式とその同定に使う `models` の比較式。 -/
theorem compare_model {I : Type t} [Category.{z} I] {X : I ⥤ C}
    {A B : Over X} (f : A ⟶ B) (i : I) :
    ((models F X).map f).left.app i ≫ δ.hom.app (B.left.obj i) =
      δ.hom.app (A.left.obj i) ≫ ((models G X).map f).left.app i :=
  δ.hom.naturality (f.left.app i)

variable (η : P ⟶ F ⋙ Q) (θ : P ⟶ G ⋙ Q)

/-- 生記録の状態写像も `send` の両端の比較と可換する。 -/
theorem compare_h (x : Step O P) (a : Paths V) :
    (send F η x).h a ≫ (stateIso δ x.dst a).hom =
      (stateIso δ x.src a).hom ≫ (send G θ x).h a :=
  δ.hom.naturality (x.h a)

/-- `one` で運んだ全ての比較射について始域の成分を比較する。 -/
theorem compare_left {x y : Step O P} (f : x ⟶ y) (a : Paths V) :
    ((one F η O).map f).left.hom.app a ≫ (stateIso δ y.src a).hom =
      (stateIso δ x.src a).hom ≫ ((one G θ O).map f).left.hom.app a :=
  compare_map δ f.left.hom a

/-- `one` で運んだ全ての比較射について終域の成分を比較する。 -/
theorem compare_right {x y : Step O P} (f : x ⟶ y) (a : Paths V) :
    ((one F η O).map f).right.hom.app a ≫ (stateIso δ y.dst a).hom =
      (stateIso δ x.dst a).hom ≫ ((one G θ O).map f).right.hom.app a :=
  compare_map δ f.right.hom a

variable (hδ : ∀ (A : C) (x : P.obj A), Q.map (δ.hom.app A) (η.app A x) = θ.app A x)

include hδ in
/-- 設定14.9 (4) の原始データの同定から `send` の印の一致を得る。 -/
theorem compare_mark (x : Step O P) (a : Paths V) :
    Q.map (stateIso δ x.src a).hom ((send F η x).mark a) = (send G θ x).mark a :=
  hδ _ (x.mark a)

include hδ in
/-- 構成14.10b の評価式は `value_send` により観測先の比較と可換する。 -/
theorem compare_value (x : Step O P) (a : Paths V) :
    Q.map (δ.hom.app (O.obj a)) ((send F η x).value a) = (send G θ x).value a :=
  (congrArg (Q.map (δ.hom.app (O.obj a))) (value_send F η x a)).trans
    ((hδ _ (x.value a)).trans (value_send G θ x a).symm)

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 辺を忘れた両端の `stateIso` は元の比較の残る成分そのもの。 -/
theorem stateIso_pull (A : State O) (a : Paths U) :
    stateIso δ ((State.pull (paths j) O).obj A) a =
      stateIso δ A ((paths j).obj a) := rfl

/-- `State.pull` で残した経路とその終点の観測に元の比較を適用する。 -/
theorem compare_pull (A : State O) {a b : Paths U} (e : a ⟶ b) :
    ((states F (paths j ⋙ O)).obj ((State.pull (paths j) O).obj A)).left.map e ≫
        (stateIso δ A ((paths j).obj b)).hom =
      (stateIso δ A ((paths j).obj a)).hom ≫
        ((State.pull (paths j) (O ⋙ G)).obj ((states G O).obj A)).left.map e ∧
    ((states F (paths j ⋙ O)).obj ((State.pull (paths j) O).obj A)).obs b ≫
        δ.hom.app (O.obj ((paths j).obj b)) =
      (stateIso δ A ((paths j).obj b)).hom ≫
        ((State.pull (paths j) (O ⋙ G)).obj ((states G O).obj A)).obs b :=
  ⟨compare_path δ A ((paths j).map e), compare_obs δ A ((paths j).obj b)⟩

/-- 制限した比較射に `one` を施す順と、係数変更後に制限する順を両端で比較する。 -/
theorem compare_steps {x y : Step O P} (f : x ⟶ y) (a : Paths U) :
    ((one F η (paths j ⋙ O)).map ((steps j O P).map f)).left.hom.app a ≫
        (stateIso δ y.src ((paths j).obj a)).hom =
      (stateIso δ x.src ((paths j).obj a)).hom ≫
        ((steps j (O ⋙ G) Q).map ((one G θ O).map f)).left.hom.app a ∧
    ((one F η (paths j ⋙ O)).map ((steps j O P).map f)).right.hom.app a ≫
        (stateIso δ y.dst ((paths j).obj a)).hom =
      (stateIso δ x.dst ((paths j).obj a)).hom ≫
        ((steps j (O ⋙ G) Q).map ((one G θ O).map f)).right.hom.app a :=
  ⟨compare_left δ η θ f ((paths j).obj a), compare_right δ η θ f ((paths j).obj a)⟩

include hδ in
/-- 構成14.10b の残る頂点で、状態写像・印・評価の比較が辺の制限と可換する。 -/
theorem compare_keep (x : Step O P) (a : Paths U) :
    (send F η (x.keep j)).h a ≫ (stateIso δ x.dst ((paths j).obj a)).hom =
      (stateIso δ x.src ((paths j).obj a)).hom ≫ ((send G θ x).keep j).h a ∧
    Q.map (stateIso δ x.src ((paths j).obj a)).hom ((send F η (x.keep j)).mark a) =
      ((send G θ x).keep j).mark a ∧
    Q.map (δ.hom.app (O.obj ((paths j).obj a))) ((send F η (x.keep j)).value a) =
      ((send G θ x).keep j).value a :=
  ⟨compare_h δ η θ x ((paths j).obj a), compare_mark δ η θ hδ x ((paths j).obj a),
    compare_value δ η θ hδ x ((paths j).obj a)⟩

end SHIGURE.Transport.Execution.Marked.Change
