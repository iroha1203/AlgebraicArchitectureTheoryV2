import Formal.SHIGURE.Part5.Transport.ContextAlong
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# 設定14.9(4)　比較で変えられる成分と変えられない成分

## Implementation notes

記録は色とビット。色だけは自由に変更でき、零項規則は一方の色だけを
生成する。証人には記録とそのビットを保持する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.TwoColors

/-- 色は二値で、どちらの向きにも一意な比較を持つ。 -/
abbrev Color := Core (Codiscrete Bool)

/-- 比較可能な記録はビットが同じである。 -/
abbrev Entry := Color × Discrete Bool

/-- 出力型と補助型、および出力を生成する零項規則。 -/
def shape : RuleShape where
  TypeName := Bool
  outputType := true
  Rule := Unit
  arity _ := 0
  inputType _ _ := false
  resultType _ := true

/-- 記録は真の色で生成する。 -/
def data : RuleData shape where
  Data i := match (show Bool from i) with
    | true => Entry
    | false => Discrete Bool
  Parameter _ := Discrete Bool
  domain _ := Set.univ
  interpret _ x := ((⟨⟨true⟩⟩ : Color),x.val.1)

/-- 両型の比較。 -/
instance typeGroup (i : shape.TypeName) : Groupoid (data.Data i) :=
  match (show Bool from i) with
  | true => (Groupoid.ofIsGroupoid : Groupoid Entry)
  | false => inferInstanceAs (Groupoid (Discrete Bool))

/-- パラメータは離散。 -/
instance paramGroup (i : shape.Rule) : Groupoid (data.Parameter i) :=
  inferInstanceAs (Groupoid (Discrete Bool))

/-- 色の比較の一意性。 -/
theorem color_ext {x y : Color} (f g : x ⟶ y) : f = g :=
  Core.hom_ext (Unit.ext _ _)

/-- 各型で比較は存在すれば一意。 -/
instance thin (i : shape.TypeName) (x y : data.Data i) : Subsingleton (x ⟶ y) := by
  change Bool at i
  cases i
  · exact inferInstanceAs (Subsingleton ((show Discrete Bool from x) ⟶
      (show Discrete Bool from y)))
  · exact ⟨fun f g => Prod.ext (color_ext f.1 g.1) (Subsingleton.elim _ _)⟩

/-- 記録と補助型を一つずつ取り出す。 -/
def rule : Rules data (.pair (.atom true) (.atom false)) where
  Q _ := Set.univ
  invariant _ := Iff.rfl
  syntaxData := ⟨RuleComparisonGraph.recordArrows _,fun _ _ f h => f = h⟩
  witness x := (x,(show Entry from x).2)

/-- 文脈に応じて記録の色を真に統一する。 -/
def tint (a : Bool) (x : Color) : Color := ⟨⟨a || x.of.as⟩⟩

/-- 色だけを書き換える規則の写像。 -/
def paint (a : Bool) : RuleMap data data where
  onData i := by
    change Bool at i
    cases i
    · exact id
    · exact fun (x : Entry) => (tint a x.1,x.2)
  onParameter _ := id
  domain_mem _ _ := Set.mem_univ _
  interpret_comm _ _ := by cases a <;> rfl

/-- 二色の間の比較。 -/
def shift (x y : Color) : x ⟶ y := ⟨⟨(),(),rfl,rfl⟩⟩

/-- 比較は色を替えてもビットの比較を保つ。 -/
def lift (a : Bool) (i : shape.TypeName) : LiftMap ((paint a).onData i) where
  send := by
    change Bool at i
    cases i
    · exact fun e => e
    · exact fun e => (shift _ _,e.2)
  identity _ := Subsingleton.elim _ _
  composition _ _ := Subsingleton.elim _ _

/-- 候補評価の一致を両端に挿入する。 -/
def edges (a : Bool) :
    RuleComparisonMap (paint a) rule.syntaxData.graph rule.syntaxData.graph where
  onGenerator {x y} e :=
    eqToHom ((paint a).eval_candidate x) ≫ (lift a true).send e ≫
      eqToHom ((paint a).eval_candidate y).symm

/-- 比較と証人を含む規則の輸送。 -/
def stroke (a : Bool) : LiftReading rule rule where
  θ := paint a
  types := lift a
  params _ := ⟨fun e => e,fun _ => rfl,fun _ _ => rfl⟩
  preserves _ _ _ := Set.mem_univ _
  witnesses _ := rfl
  generators := edges a
  relations _ _ _ _ e := congrArg _ (congrArg _ e)
  sound _ := Subsingleton.elim _ _

end SHIGURE.Transport.Solution.TwoColors
