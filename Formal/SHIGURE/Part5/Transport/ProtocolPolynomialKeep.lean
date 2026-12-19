import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialReading

/-!
# 構成14.10b　規則と許容記録の制限

## Implementation notes

次数条件と線形性の証明は木の等号に影響しない。
印の一致と中間状態の同定を含めた共通の制限式を用いる。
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

variable (j : L ⥤q V) (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u)

/-- 残る位置で次数指定と印を取る。 -/
def keepInitial (s : Initial d O P) : Initial (d.keep j) (paths j ⋙ O) P :=
  ⟨start j s.val,s.property.keep j⟩

/-- 恒等と合成を全ての入力で制限する。 -/
def keepRule : RuleMap (data d O P) (data (d.keep j) (paths j ⋙ O) P) where
  onData _ := (keep j d O P).obj
  onParameter
    | .identity => keepInitial j d O P
    | .composition => id
  domain_mem
    | .identity,_ => Set.mem_univ _
    | .composition,x => Fits.keep j x.property
  interpret_comm
    | .identity,_ => rfl
    | .composition,x => by
      let a : History d O P := x.val.2 (0 : Fin 2)
      let b : History d O P := x.val.2 (1 : Fin 2)
      have h : Fits (original a) (original b) := x.property
      apply original_injective
      change (restrict j O P).obj (original (join a b h)) =
        original (join ((keep j d O P).obj a) ((keep j d O P).obj b) (h.keep j))
      rw [original_join,original_join]
      exact compose_restrict j _ _ h

/-- 線形な両端比較を全節で制限する。 -/
def keepComparisons : Comparisons (keepRule j d O P) where
  send e := (keep j d O P).map e
  identity := (keep j d O P).map_id
  composition := (keep j d O P).map_comp

/-- 構成14.10b の多項式方式の辺の忘却。 -/
def reading : Solution.Reading (rules d O P) (rules (d.keep j) (paths j ⋙ O) P) :=
  toReading _ (keepComparisons j d O P) fun _ => allowed_restrict j

/-- 主成分への射影は線形な比較の制限と交換する。 -/
theorem main_keep {x y : Admitted d O P} (a : x ⟶ y) :
    (main (d.keep j) (paths j ⋙ O) P).map ((reading j d O P).admitted.map a) =
      (keepPart j d O P).map ((main d O P).map a) :=
  Tree.map_top _ a.hom

end SHIGURE.Transport.Execution.Marked.Poly
