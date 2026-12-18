import Formal.SHIGURE.Part5.Transport.ModeTensorSupport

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
    (n : ∀ {a b : J}, (a ⟶ b) → SignatureNames (S a) (S b)) extends Book L where
  /-- 添付木で使った宣言も同じ対応で送る。 -/
  preserves : ∀ {a b} (f : a ⟶ b), toBook.Preserves (a := a) (b := b) (n f) (index.map f)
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

/-- 逆対応に関する原始名の等式から、添付木まで含む宣言支持の反映を得る。 -/
theorem Writing.support_iff {a b : J} (e : a ≅ b)
    (h : (n e.inv).comp (n e.hom) = .identity (S a))
    (i : W.index.obj a) (t : Entry (S a) (W.index.obj a)) :
    t.move (n e.hom) (W.index.map e.hom) ∈ W.support b (W.index.map e.hom i) ↔
      t ∈ W.support a i := by
  refine ⟨fun ht => ?_,W.preserves e.hom i t⟩
  have back := W.preserves e.inv _ _ ht
  have p (x : W.index.obj a) : W.index.map e.inv (W.index.map e.hom x) = x :=
    (W.index.mapIso e).toEquiv.left_inv x
  have q : (t.move (n e.hom) (W.index.map e.hom)).move (n e.inv) (W.index.map e.inv) = t := by
    cases t with
    | sort s => exact congrArg Entry.sort (congrArg (fun v => v.onSort s) h)
    | total f => exact congrArg Entry.total (congrArg (fun v => v.onTotal f) h)
    | quantity j => exact congrArg Entry.quantity (congrArg (fun v => v.onQuantity j) h)
    | law l => exact congrArg Entry.law (p l)
  rwa [q,p] at back

/-- テンソル表示を備えた全域理論の許可対応。 -/
abbrev PresentationData {I : Type u} {K : I → Type u} (r : J ⥤ Base K)
    (E : ∀ a, Equations k (r.obj a).lang.P.signature) :=
  Writing E (fun f => (r.map f).lang.names)

/-- 全域の完全底射では、宣言支持の包含は双方向に成立する。 -/
theorem exact_support {I : Type u} {K : I → Type u} (r : J ⥤ Base K)
    (E : ∀ a, Equations k (r.obj a).lang.P.signature) (B : PresentationData r E)
    {a b : J} (e : a ≅ b) (i : B.index.obj a) (t : Entry _ (B.index.obj a)) :
    t.move (r.map e.hom).lang.names (B.index.map e.hom) ∈ B.support b (B.index.map e.hom i) ↔
      t ∈ B.support a i :=
  B.support_iff e (congrArg (fun f => f.lang.names) (r.mapIso e).hom_inv_id) i t

end SHIGURE.Transport.Exact.TensorTest
