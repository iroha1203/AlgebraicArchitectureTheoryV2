import Formal.SHIGURE.Part5.Transport.CompleteEquivalence
import Formal.SHIGURE.Part5.Transport.ExactFiber

/-!
# 系14.10a　実現の座標変更と解の端点同定

## Implementation notes

標準表示と座標を取り直した表示では、固定する実現も端点関手も変わる。
そこで構成14.4 の比較同型を両側に挿入した可換正方形を示す。
同じ底射の二つの持ち上げを用いる形にして、`Row.standard` と `Row.family`、
係数担体を固定した `Row.fixedStandard` と `Row.fixedChosen` に共通に使う。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

/-- 端点比較と固定同定の合成に対する座標変更の自然性。最後の恒等射は
構成8.8 の固定対象を文字通り関手の像に取ったときの同定である。 -/
private theorem compare_identification {A : Type i} [Category.{k} A]
    {B : Type i'} [Category.{k'} B] {F G : A ⥤ B} (δ : F ≅ G)
    {x y a : A} (f : x ⟶ y) (g : y ⟶ a) :
    (F.map f ≫ F.map g ≫ 𝟙 _) ≫ δ.hom.app a =
      δ.hom.app x ≫ G.map f ≫ G.map g ≫ 𝟙 _ := by
  rw [Category.comp_id, Category.comp_id, Category.assoc,
    δ.hom.naturality, δ.hom.naturality_assoc]

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R) {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {J : Type i'} [Category.{k'} J]
    {P : A ⥤ J} {b b' : J} {e : b ≅ b'} {E E' : Type m}

/-- 系14.10a。構成14.4 の座標を選び直すと、解の固定同定は
実現の比較同型と可換である。記録の座標 C、内部の配置 l と値写像 j は共通に
固定し、意味圏の持ち上げだけを変える。このとき記録と評価値が一致する。 -/
theorem solutions_compare (F G : Exact.FiberLift P e) (L : Exact.FiberLift P e.symm)
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid (P.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid (P.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) (x : Fiber t V.holds) :
    let y := (C.solutions H Q hQ Φ (F.equivalence L) p a t l j V).obj x
    let y' := (C.solutions H Q hQ Φ (G.equivalence L) p a t l j V).obj x
    let δ := F.compareIso G
    let c := Φ.obj ((C.undo H Q hQ).obj y.fst.fst)
    y.fst.iso.hom.iso.hom ≫ δ.hom.app a.of =
      ((p.functor (P.Fiber b')).map ((mapChangesIso δ).hom.app c)).iso.hom ≫
        y'.fst.iso.hom.iso.hom ∧
    y.fst.fst = y'.fst.fst ∧ y.snd.as.val = y'.snd.as.val := by
  cases p
  · intro y y' δ c
    exact ⟨compare_identification δ
      (Φ.map ((C.undoIso H Q hQ).hom.app x.fst.fst)).iso.hom.left
      x.fst.iso.hom.iso.hom, rfl, rfl⟩
  · intro y y' δ c
    exact ⟨compare_identification δ
      (Φ.map ((C.undoIso H Q hQ).hom.app x.fst.fst)).iso.hom.right
      x.fst.iso.hom.iso.hom, rfl, rfl⟩

/-- 系14.10a の座標比較。評価条件を課す前の任意の同定付き記録でも、
記録の座標 C、内部の配置 l と値写像 j を固定して意味圏の持ち上げを変えると、
対応する二つの記録で有限式の値が一致する。 -/
theorem formula_compare (F G : Exact.FiberLift P e) (L : Exact.FiberLift P e.symm)
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid (P.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid (P.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (x : RecordEndpointFiber Φ p a) :
    (C.formula H Q hQ Φ (F.equivalence L) p a t l j).eval
      ((C.marked H Q hQ Φ F.functor p a).obj x) =
    (C.formula H Q hQ Φ (G.equivalence L) p a t l j).eval
      ((C.marked H Q hQ Φ G.functor p a).obj x) := by
  have transport (T : Exact.FiberLift P e) :=
    (Evaluation.respects (C.markedEquivalence H Q hQ Φ (T.equivalence L) p a)
      t l j).eval_map x
  exact (transport F).trans (transport G).symm

end SHIGURE.Transport.Solution.Complete.Coordinates
