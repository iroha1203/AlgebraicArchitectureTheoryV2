import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialReading

/-!
# 構成14.10b　生の規則と許容記録の係数変更

## Implementation notes

第7章で輸送した原始操作を合成する。印の適合性には印の写像の自然性を使い、
合成の出力には加群層の逆像と中間図式の同定の交換式を使う。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

variable (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q) (d : Bounds V) (O : Paths V ⥤ Carrier X)

/-- 逆像を取った図式と各頂点の印。 -/
def baseInitial (s : Initial d O P) : Initial d (O ⋙ pull f) Q :=
  ⟨Change.initial (pull f) η s.val,s.property.change f⟩

/-- 係数変更で恒等と合成を運ぶ。 -/
def baseRule : RuleMap (data d O P) (data d (O ⋙ pull f) Q) where
  onData _ := (baseChange f η d O).obj
  onParameter
    | .identity => baseInitial f η d O
    | .composition => id
  domain_mem
    | .identity,_ => Set.mem_univ _
    | .composition,x => Change.fits (pull f) η x.property
  interpret_comm
    | .identity,x => original_injective (Change.unit_map (pull f) η x.val.1.val)
    | .composition,x => by
      let a : History d O P := x.val.2 (0 : Fin 2)
      let b : History d O P := x.val.2 (1 : Fin 2)
      have h : Fits (original a) (original b) := x.property
      apply original_injective
      change (Change.raw (pull f) η O).obj (original (join a b h)) =
        original (join ((baseChange f η d O).obj a) ((baseChange f η d O).obj b)
          (Change.fits (pull f) η h))
      rw [original_join,original_join]
      exact Change.compose_map (pull f) η h

/-- 生成像に限らず全記録の線形比較を運ぶ。 -/
def baseComparisons : Comparisons (baseRule f η d O) where
  send e := (baseChange f η d O).map e
  identity := (baseChange f η d O).map_id
  composition := (baseChange f η d O).map_comp

/-- 係数変更の際に Law と原始制約を運ぶ。 -/
def baseReading : Solution.Reading (rules d O P) (rules d (O ⋙ pull f) Q) :=
  toReading _ (baseComparisons f η d O) fun _ => Change.valid_send (pull f) η

/-- 主成分への射影は比較の係数変更と交換する。 -/
theorem main_base {x y : Admitted d O P} (a : x ⟶ y) :
    (main d (O ⋙ pull f) Q).map ((baseReading f η d O).admitted.map a) =
      (changePart f η d O).map ((main d O P).map a) :=
  Tree.map_top _ a.hom

end SHIGURE.Transport.Execution.Marked.Poly
