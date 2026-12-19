import Formal.SHIGURE.Part5.Transport.SolutionAdmissible

/-!
# 設定14.9(1)　零項規則と二つの証人

## Implementation notes

ビットをパラメータとする零項規則で記録を作る。比較は離散、
各候補間の記録の比較をすべて生成辺に取る。証人の第二成分を
反転すると、型ごとの恒等写像を使う輸送に失敗する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.BitRules

/-- 出力型と零項規則を一つずつ取る。 -/
def shape : RuleShape where
  TypeName := Unit
  outputType := ()
  Rule := Unit
  arity _ := 0
  inputType _ _ := ()
  resultType _ := ()

/-- パラメータはビット、記録はその離散圏の対象。 -/
def data : RuleData shape where
  Data _ := Discrete Bool
  Parameter _ := Bool
  domain _ := Set.univ
  interpret _ x := .mk x.val.1

/-- 出力の比較はビットの等しさ。 -/
instance bitGroupoid : Groupoid (data.Data shape.outputType) :=
  inferInstanceAs (Groupoid (Discrete Bool))

/-- ビット間の比較の一意性。 -/
instance bitThin (x y : data.Data shape.outputType) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((show Discrete Bool from x) ⟶ (show Discrete Bool from y)))

/-- 記録の値とその関数値を証人として持つ。 -/
def rules (g : Bool → Bool) : Rules data (.pair (.atom ()) (.atom ())) where
  Q _ := Set.univ
  invariant _ := Iff.rfl
  syntaxData := ⟨RuleComparisonGraph.recordArrows _,fun _ _ f h => f = h⟩
  witness x := (x,Discrete.mk (g (show Discrete Bool from x).as))

/-- ビットへの任意の写像を記録とパラメータに同時に適用する。 -/
def onBits (f : Bool → Bool) : RuleMap data data where
  onData _ x := Discrete.mk (f (show Discrete Bool from x).as)
  onParameter _ := f
  domain_mem _ _ := Set.mem_univ _
  interpret_comm _ _ := rfl

/-- 比較も同じ写像で運ぶ。 -/
def comparisons (f : Bool → Bool) : Comparisons (onBits f) where
  send e := eqToHom (congrArg ((onBits f).onData _) (Discrete.ext (Discrete.eq_of_hom e)))
  identity _ := Subsingleton.elim _ _
  composition _ _ := Subsingleton.elim _ _

/-- 生成元は両端の候補の評価と輸送の可換式で付け替える。 -/
def edges (f : Bool → Bool) :
    RuleComparisonMap (onBits f) (rules id).syntaxData.graph (rules id).syntaxData.graph where
  onGenerator {x y} e :=
    eqToHom ((onBits f).eval_candidate x) ≫ (comparisons f).send e ≫
      eqToHom ((onBits f).eval_candidate y).symm

/-- 二成分とも同じビットを持つときは、すべての写像が輸送を与える。 -/
def reading (f : Bool → Bool) : Reading (rules id) (rules id) where
  θ := onBits f
  preserves _ _ _ := Set.mem_univ _
  witnesses _ := rfl
  comparisons := comparisons f
  generators := edges f
  relations _ _ _ _ e := congrArg _ (congrArg _ e)
  sound _ := Subsingleton.elim _ _

/-- 第二成分が反転した規則には指定の恒等写像で記録を運べない。 -/
theorem changed_witness :
    ¬ ∃ r : Reading (rules id) (rules Bool.not), r.θ = onBits id := by
  rintro ⟨r,hr⟩
  have e := r.witnesses (Discrete.mk false)
  rw [hr] at e
  exact Bool.false_ne_true (congrArg (fun t : Discrete Bool × Discrete Bool => t.2.as) e.symm)

end SHIGURE.Transport.Solution.BitRules
