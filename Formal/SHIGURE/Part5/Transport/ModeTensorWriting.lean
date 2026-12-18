import Formal.SHIGURE.Part5.Transport.ModeTensorTheory

/-!
# 構成14.4　テンソルの必須式・追加式・導出式の名前対応

## Implementation notes

正の式の表示とともに、型付きテンソル式の表示を同じ許可圏に置く。
宣言する式全体の名前を関手で対応させ、必須式の名前だけをその中へ埋め込む。
式の等式は入出力の形と両辺を含む。相手での導出があれば、元の必須式が
相手の必須式であることを要求しない。必須・導出どちらにも属さない追加式には、
その式を課す実現を選ぶまで、恒等対応でも導出を要求しない。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  {S : J → Signature.{u}}

/-- テンソル式の宣言全体、必須式の位置、導出可能性と型付きの名前対応。 -/
structure Writing (L : ∀ a, Equations k (S a))
    (n : ∀ {a b : J}, (a ⟶ b) → SignatureNames (S a) (S b)) where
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
  /-- 許可射では、翻訳元の必須式に限って相手の表示からの導出可能性を求める。 -/
  translated : ∀ {a b} (f : a ⟶ b) i,
    ∃ d, Valid (L b).presentation d (statement b (index.map f (required a i)))
  /-- 原始名による翻訳で、入力・出力と両辺を一緒に運ぶ。 -/
  written : ∀ {a b} (f : a ⟶ b) i, (statement a i).rename (n f) =
    statement b (index.map f i)

variable {L : ∀ a, Equations k (S a)}
  {n : ∀ {a b : J}, (a ⟶ b) → SignatureNames (S a) (S b)} (W : Writing L n)

include W in
/-- 必須式の翻訳は相手の表示から導出できる。 -/
theorem Writing.derives {a b : J} (f : a ⟶ b) (i : (L a).LawName) :
    Nonempty (Derives (L b).presentation
      ((Substitution.ofNames (n f)).expression ((L a).law i).left)
      ((Substitution.ofNames (n f)).expression ((L a).law i).right)) := by
  obtain ⟨d,h⟩ := W.translated f i
  rw [← W.written, W.original, ← Substitution.ofNames_equation] at h
  exact ⟨⟨d,h⟩⟩

/-- 完全対応では追加式と導出式を含めた Law 名の対応も全単射となる。 -/
def Writing.equiv {a b : J} (e : a ≅ b) : W.index.obj a ≃ W.index.obj b :=
  (W.index.mapIso e).toEquiv

/-- テンソル表示を備えた全域理論の許可対応。 -/
abbrev PresentationData {I : Type u} {K : I → Type u} (r : J ⥤ Base K)
    (E : ∀ a, Equations k (r.obj a).lang.P.signature) :=
  Writing E (fun f => (r.map f).lang.names)

end SHIGURE.Transport.Exact.TensorTest
