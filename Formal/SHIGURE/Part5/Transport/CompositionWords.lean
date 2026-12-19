import Formal.SHIGURE.Part3.SemanticChanges.OperationWordTranslation

/-!
# 定理14.10　記録合成における語の代入と状態写像

## Implementation notes

設定14.9 の原始成分の可換式を、第7章の型付き言語では頂点と生成辺に課す。
横の翻訳と縦の reading はともに生成辺を空語を含む語に送れる。
二経路の頂点の像は定義上同じとは限らないため、頂点の等式と語の異種等式から
翻訳自体の等式を作る。語を辺のリストにすると始点と終点を失うため、
第7章と同じく `Quiver.Path` のまま代入する。状態写像にも同じ頂点の等式を使う。
-/

open CategoryTheory SHIGURE.SemanticChanges

universe u

namespace SHIGURE.Transport.Composition

variable {X Y Z T : Type u} [Quiver.{u} X] [Quiver.{u} Y] [Quiver.{u} Z] [Quiver.{u} T]
    {X' Y' Z' : Type u} [Quiver.{u} X'] [Quiver.{u} Y'] [Quiver.{u} Z']

/-- 第7章の `WordTranslation` は頂点の像と生成辺の翻訳語で決まる。 -/
theorem translation_ext {f g : WordTranslation X Y}
    (hs : ∀ s, f.onSort s = g.onSort s)
    (he : ∀ {s t : X} (e : s ⟶ t), HEq (f.onEdge e) (g.onEdge e)) :
    f = g := by
  cases f with
  | mk p a =>
    cases g with
    | mk q b =>
      have h : p = q := funext hs
      subst q
      have ha : @a = @b := by
        funext s t e
        exact eq_of_heq (he e)
      cases ha
      rfl

/-- 第7章の語の代入の結合則。生成辺の像に `comp_word` を適用する。 -/
theorem translation_assoc (f : WordTranslation X Y) (g : WordTranslation Y Z)
    (h : WordTranslation Z T) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine translation_ext (fun _ => rfl) ?_
  intro s t e
  exact heq_of_eq (g.comp_word h (f.onEdge e)).symm

/-- 等しい翻訳は、任意の型付き語を同じ始点・終点の同じ語に送る。 -/
theorem word_of_translation_eq {f g : WordTranslation X Y} (h : f = g)
    {s t : X} (w : Quiver.Path s t) : HEq (f.word w) (g.word w) := by
  subst g
  rfl

variable (f : WordTranslation X Y) (f' : WordTranslation X' Y')
    (a : WordTranslation X X') (b : WordTranslation Y Y')
    (hs : ∀ s, b.onSort (f.onSort s) = f'.onSort (a.onSort s))
    (he : ∀ {s t : X} (e : s ⟶ t), HEq (b.word (f.onEdge e)) (f'.word (a.onEdge e)))

include hs he

/-- 設定14.9 の一段の可換式を生成辺から全ての語へ延長する。 -/
theorem word_square {s t : X} (w : Quiver.Path s t) :
    HEq (b.word (f.word w)) (f'.word (a.word w)) := by
  have h : f.comp b = a.comp f' := translation_ext hs he
  have hw := word_of_translation_eq h w
  rw [f.comp_word b w, a.comp_word f' w] at hw
  exact hw

variable (g : WordTranslation Y Z) (g' : WordTranslation Y' Z')
    (c : WordTranslation Z Z')
    (ks : ∀ s, c.onSort (g.onSort s) = g'.onSort (b.onSort s))
    (ke : ∀ {s t : Y} (e : s ⟶ t), HEq (c.word (g.onEdge e)) (g'.word (b.onEdge e)))

include ks ke

/-- 定理14.10 の翻訳成分。各段の生成辺での可換式から、合成翻訳の可換式を得る。 -/
theorem translation_pasting :
    (f.comp g).comp c = a.comp (f'.comp g') := by
  have h : f.comp b = a.comp f' := translation_ext hs he
  have k : g.comp c = b.comp g' := translation_ext ks ke
  rw [translation_assoc, k, ← translation_assoc, h, translation_assoc]

/-- 定理14.10 の二段の代入を任意の入力語で読む。長さ零の語にも適用できる。 -/
theorem word_pasting {s t : X} (w : Quiver.Path s t) :
    HEq (c.word ((f.comp g).word w)) ((f'.comp g').word (a.word w)) := by
  have h := translation_pasting f f' a b hs he g g' c ks ke
  have hw := word_of_translation_eq h w
  rw [(f.comp g).comp_word c w, a.comp_word (f'.comp g') w] at hw
  exact hw

variable {A : PartialSystem X} {B : PartialSystem Y} {C : PartialSystem Z}
    {A' : PartialSystem X'} {B' : PartialSystem Y'} {C' : PartialSystem Z'}

/-- 定理14.10 の状態成分。各段の状態写像の可換式を中間の頂点で貼り合わせ、
合成翻訳の等式に沿って第7章の `StateMap.comp` 自体を同定する。 -/
theorem state_pasting (p : StateMap f A B) (p' : StateMap f' A' B')
    (q : StateMap g B C) (q' : StateMap g' B' C')
    (i : StateMap a A A') (j : StateMap b B B') (k : StateMap c C C')
    (hp : ∀ s x, HEq (j.mapState (f.onSort s) (p.mapState s x))
      (p'.mapState (a.onSort s) (i.mapState s x)))
    (hq : ∀ s x, HEq (k.mapState (g.onSort s) (q.mapState s x))
      (q'.mapState (b.onSort s) (j.mapState s x))) :
    HEq ((p.comp q).comp k) (i.comp (p'.comp q')) := by
  have ext {u v : WordTranslation X Z'} (e : u = v)
      (l : StateMap u A C') (r : StateMap v A C')
      (h : ∀ s x, HEq (l.mapState s x) (r.mapState s x)) : HEq l r := by
    subst v
    exact heq_of_eq (StateMap.ext fun s x => eq_of_heq (h s x))
  have post {s t : Y'} (e : s = t) {x : B'.State s} {y : B'.State t} (h : HEq x y) :
      HEq (q'.mapState s x) (q'.mapState t y) := by
    subst t
    exact heq_of_eq (congrArg (q'.mapState s) (eq_of_heq h))
  refine ext (translation_pasting f f' a b hs he g g' c ks ke) _ _ ?_
  intro s x
  exact (hq (f.onSort s) (p.mapState s x)).trans (post (hs s) (hp s x))

end SHIGURE.Transport.Composition
