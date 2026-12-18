import Formal.SHIGURE.Part5.Transport.ExactReading
import Formal.SHIGURE.Part4.Ariadne.StrongLiftBijective

/-!
# 定理14.5　実現の同型から指定付きの強い持ち上げを作る

## Implementation notes

実現の名前を合わせた後で、値の表示と選択した事実を実際に作り直す。
値の同定と指定 Atom の写像は輸送元のデータから計算し、交換条件を証明する。
事実の輸送に使うのは重複を除いた添字の逆写像である。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.Exact.Total

variable {I : Type u} {C : Type v} [Category.{w} C]
  {K : I → Type u} {R : Display I C} {X : Total K R} {b : Base K}

/-- 完全な底射が誘導する Atom 添字の全単射。 -/
def indices {a : Base K} (e : a ≅ b) : a.lang.Index ≃ b.lang.Index where
  toFun := e.hom.lang.index
  invFun := e.inv.lang.index
  left_inv j := congrArg (fun f : a ⟶ a => f.lang.index j) e.hom_inv_id
  right_inv j := congrArg (fun f : b ⟶ b => f.lang.index j) e.inv_hom_id

variable (e : X.base ≅ b) {Y : C} (i : X.obj ≅ Y)

/-- 逆の名前で入力を取り、実現の同型を順方向に適用した事実。 -/
def movedFacts : b.lang.Index ↪ R.facts.obj Y :=
  ((indices e).symm.toEmbedding.trans X.atom).trans
    (R.facts.mapIso i).toEquiv.toEmbedding

/-- 元の添字での事実は輸送先の対応する事実に移る。 -/
theorem movedFacts_apply (j : X.base.lang.Index) :
    movedFacts e i (e.hom.lang.index j) = R.facts.map i.hom (X.atom j) := by
  change R.facts.map i.hom (X.atom ((indices e).symm (indices e j))) = _
  rw [Equiv.symm_apply_apply]

/-- 同じ入力同定で指定された値対象に出力を移す。 -/
def movedFrame : R.values.obj Y ≅ (Values.prescribed K).obj b :=
  (R.values.mapIso i).symm ≪≫ X.frame ≪≫ (Values.prescribed K).mapIso e

/-- 実現の射を通してから読むと、元の値を底射で送った結果と一致する。 -/
theorem movedFrame_square :
    R.values.map i.hom ≫ (movedFrame e i).hom =
      X.frame.hom ≫ (Values.prescribed K).map e.hom := by
  simp [movedFrame]

/-- 名前の層での同じ可換式。 -/
theorem movedFrame_names :
    (Values.vocabulary I).map (R.values.map i.hom) ≫
      (Values.vocabulary I).map (movedFrame e i).hom =
      (Values.vocabulary I).map X.frame.hom ≫ (Base.vocabulary K).map e.hom :=
  congrArg (fun f => (Values.vocabulary I).map f) (movedFrame_square e i)

/-- 再添字づけた事実が指定された宣言で読めることを確認する。 -/
theorem movedFacts_label (j : b.lang.Index) :
    declaration (movedFrame e i).hom.lang (R.label Y (movedFacts e i j)) = b.lang.label j := by
  obtain ⟨k,rfl⟩ := (indices e).surjective j
  change declaration _ (R.label Y (movedFacts e i (e.hom.lang.index k))) = _
  rw [movedFacts_apply, R.natural]
  have h := congrArg (fun g => declaration g (R.label X.obj (X.atom k))) (movedFrame_names e i)
  simp only [declaration_comp] at h
  refine h.trans ?_
  change declaration e.hom.lang (declaration X.frame.hom.lang (R.label X.obj (X.atom k))) = _
  rw [X.labelled]
  exact e.hom.lang.label k

variable (hi : Values.Fixes (R.values.map i.hom)) (same : (R.values.obj Y).lang = b.lang)
  (over : (Values.vocabulary I).map (R.values.map i.hom) ≫ eqToHom same =
    (Values.vocabulary I).map X.frame.hom ≫ (Base.vocabulary K).map e.hom)

/-- 構成14.4 の輸送先。同定が宣言を変えないことは射の名前への条件から従う。 -/
def move : Total K R where
  base := b
  obj := Y
  frame := movedFrame e i
  same := same
  fixed := by
    let j := (R.values ⋙ Values.vocabulary I).mapIso i
    apply (cancel_epi j.hom).mp
    exact (movedFrame_names e i).trans over.symm
  scalar := (Values.Fixes.inv (R.values.mapIso i) hi).comp
    (X.scalar.comp (Values.fixes_prescribed e.hom))
  atom := movedFacts e i
  labelled := movedFacts_label e i

/-- 底射と担体同型からできる標準射とその逆。 -/
def standard : X ≅ move e i hi same over where
  hom := ⟨e.hom,i.hom,movedFrame_square e i,fun j => (movedFacts_apply e i j).symm⟩
  inv := {
    base := e.inv
    map := i.inv
    square := by
      change R.values.map i.inv ≫ X.frame.hom =
        (movedFrame e i).hom ≫ (Values.prescribed K).map e.inv
      simp [movedFrame]
    facts := by
      intro j
      change (R.facts.map i.hom ≫ R.facts.map i.inv) (X.atom (e.inv.lang.index j)) = _
      rw [← Functor.map_comp, i.hom_inv_id, Functor.map_id]
      rfl }
  hom_inv_id := Hom.ext e.hom_inv_id i.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id i.inv_hom_id

/-- 定理14.5 の強い opcartesian 性。 -/
theorem strong : Ariadne.Strong (projection K R) (standard e i hi same over).hom :=
  Ariadne.Strong.iso _ _

/-- 任意の後続の底射に対する前合成の全単射。 -/
theorem bijective (Z : Total K R) (v : b ⟶ Z.base) :
    Function.Bijective (Ariadne.precompLift (projection K R) (standard e i hi same over).hom
      (Z := Z) v) :=
  (Ariadne.strong_iff _ _).mp (strong e i hi same over) Z v

end SHIGURE.Transport.Exact.Total
