import Formal.SHIGURE.Part5.Transport.ProtocolBaseJoin
import Formal.SHIGURE.Part5.Transport.MarkedProtocolReading

/-!
# 構成14.10b　係数変更による規則の輸送

## Implementation notes

規則の適用域と出力の計算を生記録上で先に行う。
さらに全ての比較射と生成候補の表示を運び、定理14.10 の reading を構成する。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

/-- 係数変更に沿う規則データの写像。 -/
def ruleMap (O : Paths V ⥤ C) :
    RuleMap (data O P) (data (O ⋙ F) Q) where
  onData _ := (raw F η O).obj
  onParameter
    | .identity => initial F η
    | .composition => id
  domain_mem
    | .identity,_ => Set.mem_univ _
    | .composition,x => fits F η x.property
  interpret_comm
    | .identity,x => unit_map F η x.val.1
    | .composition,x => compose_map F η x.property

/-- 全ての比較射への作用。 -/
def comparisons (O : Paths V ⥤ C) : Comparisons (ruleMap F η O) where
  send e := (raw F η O).map e
  identity := (raw F η O).map_id
  composition := (raw F η O).map_comp

/-- 候補同士の比較を移す。 -/
def edges (O : Paths V ⥤ C) :
    RuleComparisonMap (ruleMap F η O) (presentation O P).graph
      (presentation (O ⋙ F) Q).graph where
  onGenerator {x y} e :=
    eqToHom ((ruleMap F η O).eval_candidate x) ≫ (comparisons F η O).send e ≫
      eqToHom ((ruleMap F η O).eval_candidate y).symm

/-- 生成元の比較と候補の評価は可換。 -/
theorem sound (O : Paths V ⥤ C) :
    GeneratorTransportSound (edges F η O) (comparisons F η O).raw (fun _ => rfl) := by
  intro x y e
  let a := (ruleMap F η O).eval_candidate x
  let b := (ruleMap F η O).eval_candidate y
  change (comparisons F η O).send e ≫ eqToHom b.symm =
    eqToHom a.symm ≫ eqToHom a ≫ (comparisons F η O).send e ≫ eqToHom b.symm
  simp

/-- 係数変更は独立の許容条件と全節の witness を保つ。 -/
def reading (O : Paths V ⥤ C) : Solution.Reading (rules O P) (rules (O ⋙ F) Q) where
  θ := ruleMap F η O
  preserves _ x := valid_send (x := Tree.main x) F η
  witnesses _ := rfl
  comparisons := comparisons F η O
  generators := edges F η O
  relations := fun _ _ _ _ h => congrArg _ (congrArg _ h)
  sound := sound F η O

/-- 許容記録上の係数変更は根の比較を送る。 -/
theorem main_map {x y : Admitted O P} (f : x ⟶ y) :
    (main (O ⋙ F) Q).map ((reading F η O).admitted.map f) =
      (one F η O).map ((main O P).map f) := Tree.map_top (one F η O) f.hom

end SHIGURE.Transport.Execution.Marked.Change
