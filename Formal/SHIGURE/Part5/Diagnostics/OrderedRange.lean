import Formal.SHIGURE.Part5.Diagnostics.OrderedRename

/-!
# 構成16.2a　完全な名前替えによる実現像と粗視化の移送

## Implementation notes

構成14.4・定理14.5 で運ぶ Source と各値の対応を、Law 添字を同定した表示で使う。
三つ組の全単射を `Equiv.subtypeEquiv` で実現像に制限すれば、同じ値を与える Source が
複数あっても代表元の選択を避けられる。粗視化との可換性は実現した値で判定するので、
射影を未実現の値まで比較する必要がない。宣言被覆では `move_bits` が所属列の対応を与える。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact
universe u w
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S T L : Type w} {W W' : L → Type*}
  (D : ReadingData S L W) (D' : ReadingData T L W')
  {R R' : Type*} (r : S → R) (r' : T → R')
  {B B' : Type*} (b : S → B) (b' : T → B')
  (e : S ≃ T) (v : ∀ l, W l ≃ W' l) (er : R ≃ R') (eb : B ≃ B')
  (hr : ∀ s, r' (e s) = er (r s)) (hv : ∀ l s, D'.value l (e s) = v l (D.value l s))
  (hb : ∀ s, b' (e s) = eb (b s))

include hr hv hb in
/-- 構成16.2a の `raw` の移送公式。構成14.4 の原始観測と各指定式の値の対応、
および宣言支持から得る所属情報の対応を成分ごとに用いる。 -/
theorem move_raw (s : S) :
    raw D' r' b' (e s) =
      (er.prodCongr ((Equiv.piCongrRight v).prodCongr eb)) (raw D r b s) :=
  Prod.ext (hr s) (Prod.ext (funext fun l => hv l s) (hb s))

/-- 構成16.2a での二つの `read` の実現像の全単射。完全な名前替えでの Source と
三成分の対応から、移動先の実現値をすべて尽くすことも従う。 -/
def readEquiv : Set.range (raw D r b) ≃ Set.range (raw D' r' b') := by
  let E := er.prodCongr ((Equiv.piCongrRight v).prodCongr eb)
  have h := move_raw D D' r r' b b' e v er eb hr hv hb
  refine Equiv.subtypeEquiv E ?_
  intro x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨e s, h s⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := e.surjective t
    exact ⟨s, E.injective ((h s).symm.trans ht)⟩

/-- 構成16.2a の `readEquiv` は、完全対応で同じ Source を運んだ reading を返す。 -/
theorem readEquiv_apply (s : S) :
    readEquiv D D' r r' b b' e v er eb hr hv hb (read D r b s) = read D' r' b' (e s) :=
  Subtype.ext (move_raw D D' r r' b b' e v er eb hr hv hb s).symm

/-- 構成16.2a の `readEquiv` の逆も、定理14.5 の逆対応で Source を戻した式で読める。 -/
theorem readEquiv_symm_apply (t : T) :
    (readEquiv D D' r r' b b' e v er eb hr hv hb).symm (read D' r' b' t) =
      read D r b (e.symm t) := by
  rw [Equiv.symm_apply_eq, readEquiv_apply, Equiv.apply_symm_apply]

/-- 構成16.2a で実現像の全単射は粗視化と可換。完全な名前替えによる
観測の射影と所属列の射影の対応を、実現する各 Source 上で用いる。 -/
theorem readEquiv_project {C C' A A' : Type*}
    (p : R → C) (p' : R' → C') (g : B → A) (g' : B' → A')
    (ec : C ≃ C') (ea : A ≃ A')
    (hp : ∀ s, p' (r' (e s)) = ec (p (r s))) (hg : ∀ s, g' (b' (e s)) = ea (g (b s))) :
    readEquiv D D' (p ∘ r) (p' ∘ r') (g ∘ b) (g' ∘ b') e v ec ea hp hv hg ∘
        project D r b p g =
      project D' r' b' p' g' ∘ readEquiv D D' r r' b b' e v er eb hr hv hb := by
  funext t
  obtain ⟨s, rfl⟩ := onto D r b t
  rw [Function.comp_apply, Function.comp_apply, readEquiv_apply]
  exact readEquiv_apply D D' (p ∘ r) (p' ∘ r') (g ∘ b) (g' ∘ b') e v ec ea hp hv hg s

/-- 構成16.2a の二段階の被覆で、完全な名前替えと粗視化は可換。
構成14.4 の原始観測・Law 評価・参照宣言を同時に運び、両被覆の所属列の対応は
`move_bits` から導出する。 -/
theorem move_project_pair {I : Type u} {X Y : Vocabulary I} (n : X ≅ Y)
    {U : DeclarationContext X.P} (C F : DeclarationCover U)
    (refs : S → Set (Declaration X.P)) (refs' : T → Set (Declaration Y.P))
    (hRefs : ∀ s, refs' (e s) = Exact.declarations n '' refs s)
    {P P' : Type*} (p : R → P) (p' : R' → P') (ec : P ≃ P')
    (hp : ∀ s, p' (r' (e s)) = ec (p (r s))) :
    let bc := bits C refs
    let bc' := bits (moveCover n C) refs'
    let bf := fun s => (bc s, bits F refs s)
    let bf' := fun t => (bc' t, bits (moveCover n F) refs' t)
    let hc := congrFun (move_bits e n C refs refs' hRefs)
    let hf := congrFun (move_bits e n F refs refs' hRefs)
    readEquiv D D' (p ∘ r) (p' ∘ r') bc bc' e v ec (Equiv.refl _) hp hv hc ∘
        project D r bf p Prod.fst =
      project D' r' bf' p' Prod.fst ∘ readEquiv D D' r r' bf bf' e v er (Equiv.refl _)
        hr hv (fun s => Prod.ext (hc s) (hf s)) := by
  intro bc bc' bf bf' hc hf
  exact readEquiv_project D D' r r' bf bf' e v er (Equiv.refl _) hr hv
    (fun s => Prod.ext (hc s) (hf s)) p p' Prod.fst Prod.fst ec (Equiv.refl _) hp hc

end SHIGURE.Diagnostic.Refinement
