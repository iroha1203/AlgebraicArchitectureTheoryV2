import Formal.SHIGURE.Part1.Pullback
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# 設定14.1　観測する事実と値域の変更

## Implementation notes

状態の組と値を第1章の Reading から取り出す。固定値域への写像の圏を
Over で表すと、値の再符号化は後合成関手になる。宣言の制限には同じ
Reading の閉文脈を使い、Law の名前、側と入力を別々に保持する。
存在式の証人は Prop の存在証明から選び直さず、入力の一部として運ぶ。
-/

universe u v w x
namespace SHIGURE.Transport
open CategoryTheory

variable {a b : Reading.{u,v,w,x}}

/-- 観測された Law の側と、その値を読む入力。 -/
structure LawSample (a : Reading.{u,v,w,x}) where
  /-- 宣言の識別子。 -/
  name : a.presentation.laws.LawName
  /-- 前件または結論の指定。 -/
  side : LawSide
  /-- 同じ Law を複数の入力で読める。 -/
  args : Assignment a.structureData.carrier (a.presentation.laws.statement name).context

/-- 読み取る原始事実・入力組・Law 値を選ぶ。選択は閉文脈の中で行う。 -/
structure Selection (a : Reading.{u,v,w,x}) where
  /-- 宣言と型付きの組、値または関係の成立を含む。 -/
  facts : Set (EvaluationAtom a.structureData)
  /-- 事実の名前を文脈に含める。 -/
  declared : ∀ f ∈ facts, Declaration.ofFact f ∈ a.context.declarations
  /-- 観測写像に渡す組。 -/
  inputs : Set (a.observation.product.Values a.structureData.carrier)
  /-- 真偽を読む Law の位置。 -/
  laws : Set (LawSample a)
  /-- 選択した Law の支持は宣言文脈の閉性で保護される。 -/
  named : ∀ l ∈ laws, Declaration.law l.name ∈ a.context.declarations

/-- 入力の組に対する観測を、固定値域の上の対象とする。 -/
def observation (a : Reading.{u,v,w,x}) : Over a.observation.Output :=
  Over.mk (asHom a.observation.read)

/-- 観測の値域変更と状態写像を合成しても各入力の値は一致する。 -/
def readingArrow (c : ReadingComparison a b) :
    (Over.map (asHom c.value)).obj (observation a) ⟶ observation b :=
  Over.homMk (asHom (c.contexts.mapValues c.state.onSort))
    (by ext e; exact c.commutes e)

/-- 値域をさらに変更しても、読み取る状態の成分は変わらない。 -/
theorem read_after_change (c : ReadingComparison a b) {O : Type u}
    (v : b.observation.Output → O) (s : Selection a) (e : s.inputs) :
    ((Over.map (asHom v)).obj (observation b)).hom
      (((Over.map (asHom v)).map (readingArrow c)).left e.val) =
      v (c.value (a.observation.read e.val)) :=
  congrArg v (c.commutes e.val)

/-- 選択した Law の真偽を、翻訳後の同じ側・同じ入力で比較する。 -/
theorem read_law (c : ReadingComparison a b) (s : Selection a) (l : s.laws) :
    let p := LawSide.formula (a.presentation.laws.statement l.val.name) l.val.side
    p.Holds a.structureData l.val.args →
      (c.interpretation.translation.formula p).Holds b.structureData
        (c.interpretation.mapStates c.state l.val.args) := by
  intro p h
  exact (c.interpretation.pullback_formula_iff _ c.targetModel p _).mp
    (c.state.holds_map p _ h)

/-- 組に追加した証人を明示した存在式の観測。 -/
structure Witness {sig : Signature.{u}} (A : Structure sig) {Γ : List sig.SortType}
    {t : sig.SortType} (p : Formula sig (t :: Γ)) (e : Assignment A.carrier Γ) where
  /-- 実際に記録した値。 -/
  value : A.carrier t
  /-- この値で本体が成立する。 -/
  valid : p.Holds A (Assignment.cons value e)

/-- 存在式の観測に付随する証人を状態写像の像へ送る。 -/
def sendWitness (c : ReadingComparison a b) {Γ : List a.presentation.signature.SortType}
    {t : a.presentation.signature.SortType} {p : Formula a.presentation.signature (t :: Γ)}
    {e : Assignment a.structureData.carrier Γ} (d : Witness a.structureData p e) :
    Witness b.structureData (t := c.interpretation.onSort t)
      (c.interpretation.translation.formula p) (c.interpretation.mapStates c.state e) where
  value := c.state.onSort t d.value
  valid := by
    have h := (c.interpretation.pullback_formula_iff _ c.targetModel p _).mp
      (c.state.holds_map p _ d.valid)
    simpa only [Interpretation.mapStates, Assignment.map_cons, Assignment.mapSorts_cons] using h

/-- 記録した値そのものを使って翻訳後の存在式を得る。 -/
theorem read_exists (c : ReadingComparison a b) {Γ : List a.presentation.signature.SortType}
    {t : a.presentation.signature.SortType} {p : Formula a.presentation.signature (t :: Γ)}
    {e : Assignment a.structureData.carrier Γ} (d : Witness a.structureData p e) :
    (c.interpretation.translation.formula p.ex).Holds b.structureData
      (c.interpretation.mapStates c.state e) := by
  rw [Translation.formula_ex, Formula.holds_ex]
  exact ⟨c.state.onSort t d.value, (sendWitness c d).valid⟩

end SHIGURE.Transport
