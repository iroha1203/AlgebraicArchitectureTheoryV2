import Formal.SHIGURE.Part5.Transport.TensorClauseSquare
import Mathlib.Data.Part

/-!
# 定理14.2　テンソル式と部分操作のグラフの逐次代入

## Implementation notes

解釈の構文は図式を与える前に固定する。合成は中間の署名を明記した逐次代入で表す。
全ての制約を一つの式に展開すると、中間の入力テンソルの並べ替えやグラフの
定義域が見えなくなるため、各段で実際の関係と部分操作を復元する。
機能性が成立しない図式で任意の値を選ばず、mathlib の `Part` で評価を表す。

`eval` は係数変更と無関係に各段のグラフの機能性だけを調べる。
`checked` は元の図式で定理14.2 の各段の条件も調べる。比較先では `eval` を用い、
その定義可能性も含めて関手の同定を証明する。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorDomainStructure

/-- 設定14.1 の固定した翻訳の列。括弧付けを保存して合成整合の比較に使う。 -/
inductive TheoryPath (k : Type u) [CommRing k] : Signature.{u} → Signature.{u} → Type (u + 1) where
  /-- 宣言を全て固定する恒等解釈。 -/
  | unit (S) : TheoryPath k S S
  /-- 部分操作をグラフで与えた解釈の一段。 -/
  | step {S T} {i : SemanticChanges.TensorTheory.Substitution k S T}
      (d : Translation i) : TheoryPath k S T
  /-- 先に左の翻訳を施し、次に右の翻訳を代入する。 -/
  | comp {S T U} (p : TheoryPath k S T) (q : TheoryPath k T U) : TheoryPath k S U

namespace TheoryPath
variable {k R : Type u} [CommRing k] [CommRing R] {S T U V : Signature.{u}}
  {C : Type v} [Category.{w} C]

/-- 各翻訳の構文中の係数に環射を適用する。 -/
def change (b : k →+* R) (p : TheoryPath k S T) : TheoryPath R S T := by
  induction p with
  | unit S => exact .unit S
  | step d => exact .step (d.change b)
  | comp _ _ f g => exact .comp f g

/-- 理論の逐次代入の評価。構造保存射への作用も各段のグラフから計算する。 -/
def eval (p : TheoryPath k S T) : (C ⥤ Diagrams k T) → Part (C ⥤ Diagrams k S) := by
  induction p with
  | unit _ => exact Part.some
  | step d =>
    exact fun F => ⟨∀ a p, Function.Injective (project ((d.graph p).eval (F.obj a))), d.pullback F⟩
  | comp _ _ f g => exact fun F => (g F).bind f

/-- 定理14.2 の解釈の合成。対象と射を含む関手を逐次引き戻す。 -/
theorem eval_comp (p : TheoryPath k S T) (q : TheoryPath k T U) (F : C ⥤ Diagrams k U) :
    (p.comp q).eval F = (q.eval F).bind p.eval := rfl

/-- 逐次代入の両括弧付けは同じ図式で定義され、全ての射を同じ射に送る。 -/
theorem eval_assoc (p : TheoryPath k S T) (q : TheoryPath k T U) (r : TheoryPath k U V)
    (F : C ⥤ Diagrams k V) :
    (p.comp (q.comp r)).eval F = ((p.comp q).comp r).eval F :=
  Part.bind_assoc (r.eval F) q.eval p.eval

/-- 定理14.2 の一つの環射について、各対象で部分操作を拡大できる図式。 -/
abbrev Source (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]
    (C : Type v) [Category.{w} C] (S : Signature.{u}) :=
  {F : C ⥤ Diagrams k S // ∀ a p, Function.Injective (((F.obj a).dom p).subtype.baseChange R)}

variable [Algebra k R]

/-- 指定した環射での図式の拡大。関手の射は `extendTensorMapAt` による。 -/
def extend (F : Source k R C S) : C ⥤ Diagrams R S :=
  extendTensorDiagramAt R F.val F.property

/-- 元の図式で逐次代入を評価する際に、包含と核・交差についても各段で調べる。 -/
def checked (p : TheoryPath k S T) : Source k R C T → Part (Source k R C S) := by
  induction p with
  | unit _ => exact Part.some
  | step d =>
    exact fun F =>
     ⟨(∀ a p, Function.Injective (project ((d.graph p).eval (F.val.obj a)))) ∧
      (∀ a p, Function.Injective ((d.domain (F.val.obj a) p).subtype.baseChange R)) ∧
      (∀ a p, (d.graph p).Compatible R (F.val.obj a)) ∧
      (∀ a r, (d.rel r).Compatible R (F.val.obj a)),
     fun h => ⟨d.pullback F.val h.1, h.2.1⟩⟩
  | comp _ _ f g => exact fun F => (g F).bind f

/-- 一段で調べる条件は定理14.2 の元の図式におけるものだけである。 -/
theorem checked_step_iff {i : SemanticChanges.TensorTheory.Substitution k S T}
    (d : Translation i) (F : Source k R C T) :
    ((step d).checked F).Dom ↔
      (∀ a p, Function.Injective (project ((d.graph p).eval (F.val.obj a)))) ∧
      (∀ a p, Function.Injective ((d.domain (F.val.obj a) p).subtype.baseChange R)) ∧
      (∀ a p, (d.graph p).Compatible R (F.val.obj a)) ∧
      (∀ a r, (d.rel r).Compatible R (F.val.obj a)) := Iff.rfl

/-- 各段の条件を合成する。中間の図式には内側の引き戻しの結果を用いる。 -/
theorem checked_comp (p : TheoryPath k S T) (q : TheoryPath k T U)
    (F : Source k R C U) (hq : (q.checked F).Dom)
    (hp : (p.checked ((q.checked F).get hq)).Dom) :
    ((p.comp q).checked F).Dom := ⟨hq,hp⟩

/-- 検査を通過した元の図式の引き戻しは、係数に依存しない逐次代入の評価に一致する。 -/
theorem eval_checked (p : TheoryPath k S T) (F : Source k R C T) (h : (p.checked F).Dom) :
    ((p.checked F).get h).val ∈ p.eval F.val := by
  induction p with
  | unit _ => exact Part.mem_some _
  | step d => exact ⟨h.1,rfl⟩
  | comp p q ihp ihq =>
    exact Part.mem_bind (g := p.eval) (ihq F h.fst) (ihp ((q.checked F).get h.fst) h.snd)

/-- 定理14.2 の合成解釈での交換。変更後の各グラフの機能性を導き、
変更後の原始宣言から独立に得る関手と、引き戻しを拡大した関手を同定する。 -/
theorem square (p : TheoryPath k S T) (F : Source k R C T) (h : (p.checked F).Dom) :
    extend ((p.checked F).get h) ∈ (p.change (algebraMap k R)).eval (extend F) := by
  induction p with
  | unit _ => exact Part.mem_some _
  | step d =>
    obtain ⟨hu,hm,hg,hr⟩ := (checked_step_iff d F).mp h
    exact ⟨fun a => d.changed_unique R (F.val.obj a) (F.property a) (hu a) (hm a) (hg a),
      (d.functor_square R F.val F.property hu hm hg hr).symm⟩
  | comp p q ihp ihq =>
    exact Part.mem_bind (g := (p.change (algebraMap k R)).eval)
      (ihq F h.fst) (ihp ((q.checked F).get h.fst) h.snd)

/-- 定理14.2 の直接の交換同型。変更後の解釈の評価を終域とする。 -/
def interchange (p : TheoryPath k S T) (F : Source k R C T) (h : (p.checked F).Dom) :
    extend ((p.checked F).get h) ≅
      ((p.change (algebraMap k R)).eval (extend F)).get (p.square F h).fst :=
  eqToIso (p.square F h).snd.symm

end TheoryPath
end SHIGURE.Transport.TensorClause
