import Formal.SHIGURE.Part5.Transport.ModePermissionTest

/-!
# 定理14.5　テンソル実現でも底の必須式を検査する

## Implementation notes

量の自己等式とその導出を固定し、正の表示の結論だけを変える。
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

/-- 量の自己等式は底の正の必須式を置き換えられない。 -/
theorem rejects_false :
    ¬ TensorTest.valid ((CategoryTheory.Functor.const Bool).obj falseBase)
      (fun _ => selected (theory.law ())) (CommAlgCat.of ℤ ℤ) true model := by
  intro h
  let xs : Assignment raw.carrier [(),()] :=
    Assignment.cons (1 : ℤ) (Assignment.cons (0 : ℤ) .empty)
  exact Int.one_ne_zero (h ⟨(),rfl⟩ xs trivial)

/-- 同じ量に対する線形写像の等式の宣言。 -/
def names : TensorTest.PresentationData bases (fun _ => selected (theory.law ())) where
  index := (CategoryTheory.Functor.const _).obj Unit
  statement _ _ := theory.law ()
  required _ := Function.Embedding.refl Unit
  original _ _ := rfl
  proved _ _ := ⟨_,.required ()⟩
  written _ _ := by
    open SemanticChanges.TensorTheory in
      exact (Substitution.ofNames_equation (SignatureNames.identity _) _).symm.trans
        (substitution_equation_identity (theory.law ()))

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
