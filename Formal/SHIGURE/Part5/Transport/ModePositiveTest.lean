import Formal.SHIGURE.Part5.Transport.ModePermissionTest

/-!
# 定理14.5　テンソル実現でも底の必須式を検査する

## Implementation notes

量の自己等式を必須として、整数上で偽になる追加式の名前も保持する。
同じ整数モデルで、正しい結論を持つ表示の輸送と偽の結論の棄却を確認する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 二つの入力を常に等しいとする正の式。 -/
def falseWriting : PrimitivePresentation.{0} where
  signature := quantitySignature
  laws := ⟨Unit,fun _ => ⟨[(),()],.truth,.atom (.eq .here (.there .here))⟩,fun _ => .required⟩
  derived _ h := by cases h

/-- 値、量、観測の指定を維持して、偽の必須式を課す。 -/
def falseBase : Base (fun _ : Empty => ℤ) where
  lang := ⟨falseWriting,fun _ => rfl,value,embed,Empty.elim,fun _ => (),fun _ => rfl,
    Unit,fun _ => .quantity ()⟩
  data := embed.val.restrict raw
  fixed i := nomatch i

/-- 同じ量の自己等式が成立しても、底の正の必須式に反するモデルを排除する。 -/
theorem rejects_false :
    ¬ TensorTest.valid ((CategoryTheory.Functor.const Bool).obj falseBase)
      (fun _ => selected (theory.law ())) (CommAlgCat.of ℤ ℤ) true model := by
  intro h
  let xs : Assignment raw.carrier [(),()] :=
    Assignment.cons (1 : ℤ) (Assignment.cons (0 : ℤ) .empty)
  exact Int.one_ne_zero (h ⟨(),rfl⟩ xs trivial)

/-- 量の自己等式を必須、恒等と零の等式を追加とする。 -/
def listed : TensorTest.Book (S := fun _ : Index => quantitySignature) (fun _ => selected (theory.law ())) where
  index := (CategoryTheory.Functor.const _).obj Bool
  statement _ i := if (show Bool from i) then theory.law () else fails
  required _ := ⟨fun _ => true,fun x y _ => @Subsingleton.elim Unit _ x y⟩
  original _ _ := rfl
  derived _ := ∅
  separate _ _ h := h
  proof _ _ h := False.elim h

/-- 同じ表示の任意の対応で、追加式の名前と両辺を保つ。 -/
def names : TensorTest.PresentationData bases (fun _ => selected (theory.law ())) where
  toBook := listed
  preserves {a _} _ := listed.preserves_id a
  translated _ _ := ⟨_,.required ()⟩
  written _ i := by
    open SemanticChanges.TensorTheory in
      exact (Substitution.ofNames_equation (SignatureNames.identity _) _).symm.trans
        (substitution_equation_identity (if (show Bool from i) then theory.law () else fails))

/-- 同じ表示の追加名を保ちつつ、追加式には導出を要求しない。 -/
theorem additional :
    (names.equiv sign) false = false ∧
    (show names.index.obj index from false) ∉ Set.range (names.required index) ∧
    (show names.index.obj index from false) ∉ names.derived index ∧
    ¬ ∃ d, SemanticChanges.TensorTheory.Valid theory d (names.statement index false) := by
  refine ⟨rfl,?_,fun h => h,?_⟩
  · rintro ⟨i,h⟩
    exact Bool.noConfusion (show true = false from h)
  · rintro ⟨d,h⟩
    exact Int.one_ne_zero (LinearMap.congr_fun (h.sound ℤ model) (1 : ℤ))

/-- テンソル式と正の式をともに満たす指定付きモデル。 -/
def simultaneous :
    (TensorTest.row bases (fun _ => selected (theory.law ())) names (CommAlgCat.of ℤ ℤ)).Object where
  data := {
    base := base
    obj := ⟨index,⟨model,fun _ _ _ => rfl⟩⟩
    frame := Iso.refl _
    same := rfl
    fixed := rfl
    scalar := Values.fixes_id _
    atom := reading.data.atom
    labelled := fun _ => rfl }
  prescribed := rfl

/-- 実際の標準輸送に対し両方の必須式を同時に確認する。 -/
theorem accepts_true :
    let D := TensorTest.row bases (fun _ => selected (theory.law ())) names (CommAlgCat.of ℤ ℤ)
    let B := (D.canonical simultaneous sign).obj.fiber
    TensorTest.valid bases (fun _ => selected (theory.law ())) (CommAlgCat.of ℤ ℤ) index B.obj ∧
      SemanticChanges.TensorTheory.modelsProperty theory ℤ B.obj.obj :=
  TensorTest.laws bases (fun _ => selected (theory.law ())) names
    (CommAlgCat.of ℤ ℤ) simultaneous sign

end SHIGURE.Transport.Exact.Integer
