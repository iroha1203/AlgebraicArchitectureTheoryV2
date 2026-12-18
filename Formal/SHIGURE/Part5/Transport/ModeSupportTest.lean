import Formal.SHIGURE.Part5.Transport.ModePermissionTest

/-!
# 構成14.4　同じ式の異なる根拠を区別する整数例

## Implementation notes

量の自己等式を二つの必須名で宣言し、その一方だけを導出の根拠にする。
両辺を固定する可逆な名前の交換が、根拠の違いだけで不許可になる。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 整数の量の自己等式に二つの異なる必須名を与える。 -/
def twice : TensorTest.Equations ℤ quantitySignature :=
  ⟨theory.fullDomain,Bool,fun _ => theory.law ()⟩

/-- 第三の名前 none は最初の必須式だけから導出する。 -/
def duplicate : TensorTest.Book (S := fun _ : Index => quantitySignature) (fun _ => twice) where
  index := (CategoryTheory.Functor.const _).obj (Option Bool)
  statement _ _ := theory.law ()
  required _ := ⟨some,fun _ _ => Option.some.inj⟩
  original _ _ := rfl
  derived _ := {none}
  separate _ i h := by cases (show some i = none from h)
  proof _ _ _ := ⟨.required false,Valid.required (P := twice.presentation) false⟩

/-- 二つの必須名を交換し導出名を固定する。 -/
def swapNames : Option Bool ≃ Option Bool :=
  Equiv.swap (some false) (some true)

/-- 全ての式を保存し、翻訳先の必須式は反射律で証明できる。 -/
theorem swap_written :
    (∀ i, (duplicate.statement index i).rename (.identity _) =
      duplicate.statement index (swapNames i)) ∧
    (∀ i, ∃ d, Valid twice.presentation d
      (duplicate.statement index (swapNames (duplicate.required index i)))) := by
  refine ⟨fun _ => ?_, fun _ => ⟨_,.refl _⟩⟩
  exact (Substitution.ofNames_equation _ (theory.law ())).symm.trans
    (substitution_equation_identity _)

/-- 必須名への依存は実際に葉で用いた一方だけ。 -/
theorem only_first (b : Bool) :
    TensorTest.Entry.law (some b) ∈ duplicate.support index none ↔ b = false := by
  constructor
  · rintro ⟨d,h,q⟩
    cases d with
    | law i =>
      have e : some i = some b := TensorTest.Entry.law.inj q
      cases Option.some.inj e
      simp [duplicate,ProofTree.support,lawSupport,expressionSupport,twice,theory,
        equation,TensorTest.Equations.presentation] at h
      exact h
    | _ => cases q
  · intro h
    subst b
    exact ⟨.law false,Or.inr ⟨rfl,(required_law_mem_iff _ _).mpr rfl⟩,rfl⟩

/-- 同じ整数の表示で恒等対応は許可されるが、根拠名の交換は支持を保たない。 -/
theorem support_test :
    modelsProperty twice.presentation ℤ integerQuantity ∧
    duplicate.Preserves (a := index) (b := index) (.identity _) id ∧
    ¬ duplicate.Preserves (a := index) (b := index) (.identity _) swapNames := by
  refine ⟨fun _ => rfl,duplicate.preserves_id index,fun h => ?_⟩
  have e := h none _ ((only_first false).mpr rfl)
  change TensorTest.Entry.law (swapNames (some false)) ∈
    duplicate.support index (swapNames none) at e
  rw [swapNames, Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e
  exact Bool.noConfusion ((only_first true).mp e)

end SHIGURE.Transport.Exact.Integer
