import Formal.SHIGURE.Part5.Transport.ContextGridCandidate
import Formal.SHIGURE.Part5.Transport.ContextColorGrid

/-!
# 定理14.10　二文脈で生成した候補

## Implementation notes

非厳密な正方形で、零項規則のパラメータと候補評価の双方を比較する。
候補評価では両経路での評価式を挿入し、独立な記録と同じ色の比較を取り出す。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
noncomputable section
namespace SHIGURE.Transport.Solution.TwoColors

/-- 定義8.1 の適用域を満たす、任意のビットを持つ零項候補。 -/
def nullary (p : data.Parameter ()) : RuleCandidate data true :=
  ⟨.app () p (fun j => Fin.elim0 j), ⟨_,
    RuleEvaluates.app (R := data) () p
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)⟩⟩

/-- 生成される記録の色は真で、ビットは与えたパラメータに等しい。 -/
theorem nullary_eval (p : data.Parameter ()) :
    (nullary p).eval = (show data.Data true from ((⟨⟨true⟩⟩ : Color),p)) :=
  ruleEvaluates_unique (nullary p).evaluates
    (RuleEvaluates.app (R := data) () p
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _))

/-- 色を変える文脈間でも零項規則の根にあるパラメータの比較は恒等。 -/
theorem nullary_parameter (p : data.Parameter ()) :
    (grid.parameter (a := ⟨false⟩) (b := ⟨true⟩) ()
      (RuleNode.root (D := data) () p (fun j => Fin.elim0 j))).hom = 𝟙 p :=
  Subsingleton.elim _ _

/-- 二つの塗り方を順に適用した候補評価を、評価後に塗った記録へ同定する。 -/
theorem eval_paint (a b : Bool) (t : RuleCandidate data true) :
    ((paint b).candidate ((paint a).candidate t)).eval =
      (paint b).onData true ((paint a).onData true t.eval) :=
  ((paint b).eval_candidate _).trans (congrArg ((paint b).onData true) ((paint a).eval_candidate t))

/-- 二文脈での候補の比較を元の記録の比較に戻す。比較の一意性を使わずに成分を計算する。 -/
theorem nullary_comparison (p : data.Parameter ()) :
    eqToHom (eval_paint false true (nullary p)).symm ≫
      (grid.candidate (a := ⟨false⟩) (b := ⟨true⟩) () (nullary p)).hom ≫
      eqToHom (eval_paint false false (nullary p)) =
    (colors true false (nullary p).eval).hom :=
  (grid.types true).evaluated_hom (a := ⟨false⟩) (b := ⟨true⟩) () (nullary p).eval
    (eval_paint false true (nullary p)) (eval_paint false false (nullary p))

end SHIGURE.Transport.Solution.TwoColors
