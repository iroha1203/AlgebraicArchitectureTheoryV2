import Formal.SHIGURE.Part5.Transport.ModeEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian

/-!
# 設定7.1　原始名による制限とテストでの読み取り

## Implementation notes

係数を一つ固定した第7章の関手に対し、許可された原始名で引き戻して
評価した構造と、評価してから制限した構造を比較する。比較の型に全ての
射での一致も含め、合成に必要な等式を同じ関手等式から得る。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact

/-- 原始名による制限を構造と全ての構造保存射に作用させる。 -/
def restrict {S T : Signature.{u}} (n : SignatureNames S T) : Structure T ⥤ Structure S where
  obj := n.restrict
  map := n.restrictStructureMap
  map_id := n.restrictStructureMap_id
  map_comp f g := n.restrictStructureMap_comp f g

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]

/-- 設定7.1 のテストで得る原始評価。係数方式の Law 条件は M の対象に含める。 -/
structure Row (r : J ⥤ Base K) (M : Jᵒᵖ ⥤ Cat.{w,v}) where
  /-- 各許可理論のモデルで原始評価を読む。 -/
  read (a : J) : M.obj (op a) ⥤ Structure (r.obj a).lang.P.signature
  /-- このテストで読む正の Law の成立。 -/
  holds (a : J) (X : M.obj (op a)) :
    (r.obj a).lang.P.theory.Holds ((read a).obj X)
  /-- 原始名の制限と全ての射での評価が交換する。 -/
  square {a b : J} (f : a ⟶ b) :
    (M.map f.op).toFunctor ⋙ read a = read b ⋙ restrict (r.map f).lang.names

namespace Row
variable {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M)

/-- 許可理論に限った第7章の実現全体。 -/
abbrev TotalModel (M : Jᵒᵖ ⥤ Cat.{w,v}) := TotalCategory M.toPseudoFunctor'

/-- 実現から許可理論を取り出す。 -/
abbrev forget (M : Jᵒᵖ ⥤ Cat.{w,v}) := Pseudofunctor.CoGrothendieck.forget M.toPseudoFunctor'

/-- 許可理論の各対象での実際の構造。 -/
abbrev data (X : TotalModel M) := (D.read X.base).obj X.fiber

/-- 相手側のテストでの構造と原始名の制限の同定。 -/
theorem reduct {a b : J} (f : a ⟶ b) (Y : M.obj (op b)) :
    (D.read a).obj ((M.map f.op).toFunctor.obj Y) =
      (r.map f).lang.names.restrict ((D.read b).obj Y) :=
  congrArg (fun F => F.obj Y) (D.square f)

/-- 実際の構造保存射の終域を同定して得る評価の射。 -/
def state {X Y : TotalModel M} (f : X ⟶ Y) :
    StructureMap (D.data X) ((r.map f.base).lang.names.restrict (D.data Y)) :=
  (D.read X.base).map f.fiber ≫ eqToHom (D.reduct f.base Y.fiber)

/-- 等式からできる構造の同定は元を変えない。 -/
theorem eq_apply {S : Signature.{u}} {A B : Structure S} (e : A = B)
    (s) (x : A.carrier s) : HEq ((eqToHom e : A ⟶ B).onSort s x) x := by
  cases e
  exact heq_of_eq (Structure.id_apply A _ _)

/-- 各担体写像は元のテストでの状態射のままである。 -/
theorem state_apply {X Y : TotalModel M} (f : X ⟶ Y) (s) (x : (D.data X).carrier s) :
    HEq ((D.state f).onSort s x) (((D.read X.base).map f.fiber).onSort s x) :=
  eq_apply (D.reduct f.base Y.fiber) s _

end Row
end SHIGURE.Transport.Exact
