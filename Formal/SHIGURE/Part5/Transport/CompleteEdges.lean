import Formal.SHIGURE.Part5.Transport.CompleteRecords

/-!
# 系14.10a　構文の比較生成元と意味

## Implementation notes

記録の間の全比較とは独立に、元の比較生成元の添字を候補の
逆対応で変更する。両端には候補の評価の計算から得た等式を挿入する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    (G : RuleComparisonGraph.{u,v,w,z} R)

/-- 逆向きの候補を評価してから順方向に運ぶと元の値になる。 -/
theorem restored (x : RuleCandidate C.target S.outputType) :
    C.arrows.raw.obj (C.backward.candidate x).eval = x.eval :=
  (C.forward.eval_candidate _).symm.trans (congrArg RuleCandidate.eval (C.forth_candidate x))

/-- 対応先における同じ比較生成元と意味。 -/
def graph : RuleComparisonGraph C.target where
  Edge x y := G.Edge (C.backward.candidate x) (C.backward.candidate y)
  meaning {x y} g := eqToHom (C.restored x).symm ≫
    C.arrows.raw.map (G.meaning g) ≫ eqToHom (C.restored y)

/-- 生成元の名前を両端の候補の同定に沿って運ぶ。 -/
def generator {x y : RuleCandidate R S.outputType} :
    G.Edge x y ≃ (C.graph G).Edge (C.forward.candidate x) (C.forward.candidate y) :=
  Equiv.cast (congrArg₂ G.Edge (C.back_candidate x).symm (C.back_candidate y).symm)

/-- 定義8.1 の比較生成元の写像。 -/
def edges : RuleComparisonMap C.forward G (C.graph G) where
  onGenerator g := C.generator G g

/-- 候補の同定を動かしたときの比較生成元の意味。 -/
private theorem cast_meaning {x y a b : RuleCandidate R S.outputType}
    (g : G.Edge x y) (h : x = a) (k : y = b) :
    C.arrows.raw.map (G.meaning (Equiv.cast (congrArg₂ G.Edge h k) g)) =
      eqToHom (congrArg (fun t => C.arrows.raw.obj t.eval) h.symm) ≫
        C.arrows.raw.map (G.meaning g) ≫
          eqToHom (congrArg (fun t => C.arrows.raw.obj t.eval) k) := by
  subst a b
  simp

/-- 両端に挿入した計算の等式を消去して、指定された生成元の意味を得る。 -/
theorem sound : GeneratorTransportSound (C.edges G) C.arrows.raw (fun _ => rfl) := by
  intro x y g
  change _ = _ ≫ eqToHom (C.restored (C.forward.candidate x)).symm ≫
    C.arrows.raw.map (G.meaning (C.generator G g)) ≫
      eqToHom (C.restored (C.forward.candidate y))
  have h := C.cast_meaning G g (C.back_candidate x).symm (C.back_candidate y).symm
  change C.arrows.raw.map (G.meaning (C.generator G g)) = _ at h
  rw [h]
  simp

end Coordinates
end SHIGURE.Transport.Solution.Complete
