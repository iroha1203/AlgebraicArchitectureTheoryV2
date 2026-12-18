import Formal.SHIGURE.Part5.Transport.ModeTensorTheory

/-!
# 構成14.4　添付した導出木を含むテンソル式の宣言支持

## Implementation notes

第7章の Declaration が含む Law 名は必須式のものに限られる。
必須名を宣言した名前全体へ埋め込み、同じ式に異なる根拠を与えた場合を区別する。
名前の対応は印を保つ必要がないので、埋め込みは各表示で別々に使う。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

/-- テンソルの式と証明に現れる原始名および表示全体の Law 名。 -/
inductive Entry (S : Signature.{u}) (N : Type u)
  | sort (s : S.SortType)
  | total (f : S.Total)
  | quantity (q : S.Quantity)
  | law (i : N)

/-- 原始名と Law 名の対応を同時に作用させる。 -/
def Entry.move {S T : Signature.{u}} {N M : Type u}
    (n : SignatureNames S T) (m : N → M) : Entry S N → Entry T M
  | .sort s => .sort (n.onSort s)
  | .total f => .total (n.onTotal f)
  | .quantity q => .quantity (n.onQuantity q)
  | .law i => .law (m i)

/-- 全ての名前を固定する対応はどの宣言も変えない。 -/
theorem Entry.move_id {S : Signature.{u}} {N : Type u} (t : Entry S N) :
    t.move (.identity _) id = t := by cases t <;> rfl

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  {S : J → Signature.{u}}

/-- テンソル式の表示。導出式の添付木は各対象のデータとする。 -/
structure Book (L : ∀ a, Equations k (S a)) where
  /-- 必須・追加・導出の全ての名前。 -/
  index : J ⥤ Type u
  /-- 名前から型付きの式の対を取り出す。 -/
  statement : ∀ a, index.obj a → TensorLaw k (S a)
  /-- 必須式の名前の位置。 -/
  required : ∀ a, (L a).LawName ↪ index.obj a
  /-- 表示の中で必須式を同じ形のまま取り出せる。 -/
  original : ∀ a i, statement a (required a i) = (L a).law i
  /-- 必須式以外の名前のうち、導出として宣言したもの。残りは追加式。 -/
  derived : ∀ a, Set (index.obj a)
  /-- 必須と導出の指定の分離。 -/
  separate : ∀ a i, required a i ∉ derived a
  /-- 導出式として宣言したものには実際の導出を保持する。 -/
  proof : ∀ a i, i ∈ derived a → {d // Valid (L a).presentation d (statement a i)}

variable {L : ∀ a, Equations k (S a)} (B : Book L)

/-- 木の葉にある必須名は、印の付け替えより前に表示全体の名前に戻す。 -/
def Book.entry (a : J) :
    SemanticChanges.TensorTheory.Declaration (L a).presentation → Entry (S a) (B.index.obj a)
  | .sort s => .sort s
  | .total f => .total f
  | .quantity q => .quantity q
  | .law i => .law (B.required a i)

/-- 式の両辺に加えて、導出式では中間式と使用した必須名を全て数える。 -/
def Book.support (a : J) (i : B.index.obj a) : Set (Entry (S a) (B.index.obj a)) :=
  B.entry a '' (lawSupport (L a).presentation (B.statement a i) ∪
    {d | ∃ h : i ∈ B.derived a, d ∈ (B.proof a i h).val.support})

/-- ある許可射で宣言支持の包含を保つ条件。 -/
def Book.Preserves {a b : J} (n : SignatureNames (S a) (S b))
    (m : B.index.obj a → B.index.obj b) : Prop :=
  ∀ i t, t ∈ B.support a i → t.move n m ∈ B.support b (m i)

/-- 恒等対応は印や導出に依らず支持を保つ。 -/
theorem Book.preserves_id (a : J) : B.Preserves (a := a) (b := a) (.identity _) id := by
  intro i t h
  rwa [Entry.move_id]

end SHIGURE.Transport.Exact.TensorTest
