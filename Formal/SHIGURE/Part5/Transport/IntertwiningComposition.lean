import Formal.SHIGURE.Part5.Transport.IntertwiningPins

/-!
# 構成14.10c　生記録の比較の合成

## Implementation notes

定義8.1 の比較のうち、辺・共有名・固定名・保持値の可換性は全ベクトルへの作用から従う。
原始構造に対する合成の条件だけを分離し、翻訳の代表を選んだ場合にも使えるようにする。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Intertwining

variable {k R : Type u} [CommRing k] [CommRing R] {D : Input k}

/-- 構成14.10c の固定名に対する合成則。階数の同定を含むベクトルの関手性を使う。 -/
theorem pins_trans {i j l : D.Index} {f : Label D R i j} {g : Label D R j l}
    {N : D.Index → D.shape.Vertex → Type u}
    {pos : (a : D.Index) → (v : D.shape.Vertex) → N a v →
      (theory D a v).obj.signature.SortType}
    {A : OriginalNameIndex D.spec D.shape D.same D.original.theory N pos}
    (hf : Pins f A) (hg : Pins g A) : Pins (f.trans g) A := by
  intro K _ _ v p
  let F := (A.toRankedLabels D.original.rank_map v).vectors K
  let point : F.obj l → Point D l v K := fun q => ⟨pos l v q.1,q.2⟩
  refine (congrFun (act_trans f g v K) _).trans ?_
  refine (congrArg (act g v K) (hf K v p)).trans ?_
  refine (hg K v (F.map f.arrow p)).trans ?_
  exact congrArg point (FunctorToTypes.map_comp_apply F f.arrow g.arrow p).symm

/-- 定義8.1 の比較の合成。指定した合成翻訳の項について原始構造の保存が分かれば、
辺の正方形を貼り合わせ、固定名の全ベクトルと保持パラメータを順に移せる。 -/
theorem forward_trans {t : Terms D} {x y z : Raw D R}
    {f : Label D R x.index y.index} {g : Label D R y.index z.index}
    (hf : Forward t x y f) (hg : Forward t y z g) (hp : Primitive t x z (f.trans g)) :
    Forward t x z (f.trans g) := by
  refine ⟨hp,?_,pins_trans hf.source hg.source,pins_trans hf.target hg.target,
    pins_trans hf.fixed hg.fixed,?_⟩
  · intro e K _ _ p
    rw [act_trans, act_trans, Function.comp_apply, Function.comp_apply, hg.square, hf.square]
  · intro K _ _ v p
    rw [act_trans, Function.comp_apply, hf.parameter, hg.parameter]
    exact congrArg (value z v K) (congrFun (D.original.parameter.map_comp f.arrow g.arrow v) p).symm

end SHIGURE.Transport.Constraint.Intertwining
