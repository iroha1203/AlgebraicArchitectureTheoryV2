import Formal.SHIGURE.Part5.Transport.CompleteTest
import Formal.SHIGURE.Part5.Transport.CompleteEvaluation
import Formal.SHIGURE.Part5.Transport.ContextValues

/-!
# 系14.10a　宣言制限と係数変更に対する値の自然性

## Implementation notes

各節の縦の値写像を元の値写像と二つの座標から計算する。
葉で記録の比較に関する不変性を使い、有限演算で各入力の座標を消す。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Evaluation

variable {B : Type i} [Category.{k} B] (E : B ⥤ Type m)
    {V : B → Type n} (j : ∀ a, E.obj a ≃ V a)

/-- 新しい座標での各節の値関手。 -/
def values : B ⥤ Type n where
  obj := V
  map {a b} f := asHom (fun y => j b (E.map f ((j a).symm y)))
  map_id a := by
    ext y
    change j a (E.map (𝟙 a) ((j a).symm y)) = y
    rw [E.map_id]
    exact (j a).apply_symm_apply _
  map_comp {a b c} f g := by
    ext y
    change j c (E.map (f ≫ g) ((j a).symm y)) =
      j c (E.map g ((j b).symm (j b (E.map f ((j a).symm y)))))
    rw [E.map_comp,Equiv.symm_apply_apply]
    rfl

/-- 設定14.9(4) の各節での可換性。 -/
theorem natural : Formula.Natural (E := E) (E' := values E j) (fun a => j a) := by
  intro a b f x
  exact congrArg (fun y => j b (E.map f y)) ((j a).symm_apply_apply x)

/-- 輸送した評価条件も部分関手をなす。 -/
theorem maps {V : B → Type m} (j : ∀ a, E.obj a ≃ V a) (P : ∀ a, Test (E.obj a)) {a b : B} (f : a ⟶ b)
    (h : Set.MapsTo (E.map f) (P a).holds (P b).holds) :
    Set.MapsTo ((values E j).map f) ((P a).move (j a)).holds ((P b).move (j b)).holds := by
  intro y hy
  obtain ⟨x,rfl⟩ := (j a).surjective y
  rw [show (values E j).map f (j a x) = _ from natural E j f x]
  exact ((P b).move_iff _ _).mpr (h (((P a).move_iff _ _).mp hy))

variable {X : Type u} [Category.{v} X] {Y : Type w} [Category.{z} Y]
    {X' : Type i} [Category.{k} X'] {Y' : Type i'} [Category.{k'} Y']
    (G : X ≌ Y) (H : X' ≌ Y') {f : X ⥤ X'} {g : Y ⥤ Y'}
    (δ : f ⋙ H.functor ≅ G.functor ⋙ g)

/-- 逆対応で原始入力を読み直すときの、二経路の同定。 -/
def reverseSquare : g ⋙ H.inverse ≅ G.inverse ⋙ f ⋙ 𝟭 _ :=
  Functor.isoWhiskerRight G.counitIso.symm (g ⋙ H.inverse) ≪≫
    Functor.isoWhiskerLeft G.inverse (Functor.isoWhiskerRight δ.symm H.inverse) ≪≫
    Functor.isoWhiskerLeft (G.inverse ⋙ f) H.unitIso.symm

include δ in
/-- 元の式が縦の変更と可換なら、目標の式でも全ての節で可換。 -/
theorem vertical {A A' : Type m} {D D' : Type n}
    {t : Formula X A} {s : Formula X' A'} {u : A → A'} (h : Formula.Respects f t s u)
    (l : Layout.{_,_,m,n} t) (r : Layout.{_,_,m,n} s) (a : A ≃ D) (b : A' ≃ D') :
    Formula.Respects g (move G t l a) (move H s r b) (fun x => b (u (a.symm x))) := by
  induction h generalizing D D' with
  | @leaf _ _ read1 read2 u h =>
    refine .leaf (fun y => ?_)
    change b (read2.obj (H.inverse.obj (g.obj y))).as = b (u (a.symm (a (read1.obj (G.inverse.obj y)).as)))
    rw [Equiv.symm_apply_apply]
    exact congrArg b ((Discrete.eq_of_hom (read2.map ((reverseSquare G H δ).hom.app y))).trans (h _))
  | node k _ comm ih =>
    rw [move,move]
    refine .node (fun i x => (r i).2.1 (k i ((l i).2.1.symm x)))
      (fun i => ih i (l i).2.2 (r i).2.2 (l i).2.1 (r i).2.1) ?_
    intro x
    simp only [Equiv.symm_apply_apply]
    exact congrArg b (comm _)

end Evaluation
end SHIGURE.Transport.Solution.Complete
