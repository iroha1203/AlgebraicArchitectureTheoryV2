import Formal.SHIGURE.Part5.Transport.ModeIntegerTest
import Formal.SHIGURE.Part5.Transport.ModeTensorRow
import Formal.SHIGURE.Part5.Transport.ModeDomainRow
import Mathlib.CategoryTheory.Category.Preorder

/-!
# 構成14.4　許可する原始名の検査

## Implementation notes

整数の量を持つ同じモデルに対し、恒等写像を零とする式を一方だけに追加する。
名前の対応は恒等のままでも、原始名を送る条件と必須式を送る条件とが
異なることを、線形写像の値と導出の健全性から確かめる。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.TensorTheory SHIGURE.TensorRealization
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 二つの理論間の変更で、正の式と量の宣言は同じにする。 -/
def pair : Bool ⥤ Base (fun _ : Empty => ℤ) := (CategoryTheory.Functor.const _).obj base

/-- 整数上の恒等写像と零との等式。 -/
def fails : TensorLaw ℤ quantitySignature := equation (.id (.sort ())) (.zero _ _)

/-- 選んだ等式を唯一の必須式にする。 -/
def selected (l : TensorLaw ℤ quantitySignature) : TensorTest.Equations ℤ quantitySignature :=
  ⟨theory.fullDomain,Unit,fun _ => l⟩

/-- 全ての値写像を持つ例では、量の自己等式は常に導出できる。 -/
theorem allowed : TensorTest.Permitted bases (fun _ => selected (theory.law ())) :=
  fun _ i => ⟨(SemanticChanges.TensorTheory.Interpretation.identity theory).lawProof i⟩

/-- 変更元だけが恒等と零の等式を課す。 -/
def asymmetric (b : Bool) := selected (if b then theory.law () else fails)

/-- 導出があれば、整数のモデルで 1 と 0 が等しくなってしまう。 -/
theorem denied : ¬ TensorTest.Permitted pair asymmetric := by
  intro h
  obtain ⟨D⟩ := h (homOfLE (show false ≤ true by decide)) ()
  have v : Valid theory D.val
      ((Substitution.ofNames (.identity quantitySignature)).equation fails) := D.property
  rw [substitution_equation_identity] at v
  have e := v.sound ℤ model
  exact Int.one_ne_zero (LinearMap.congr_fun e (1 : ℤ))

/-- 同じ線形構造を指定定義域付き図式にも入れる。 -/
def diagram : TensorDomainStructure.Diagrams ℤ quantitySignature where
  toTensorStructure := integerQuantity
  rel i := nomatch i
  dom i := nomatch i
  partialValue i := nomatch i

/-- 量の自己等式を要求する図式と、それに対する名前の許可。 -/
theorem accepts :
    DomainTest.Permitted pair (fun _ => {theory.law ()}) ∧
    DomainTest.valid pair (fun _ => {theory.law ()}) true diagram := by
  constructor
  · intro a b f l hl
    change l.rename (.identity quantitySignature) ∈ ({theory.law ()} : Set (TensorLaw ℤ quantitySignature))
    rw [← Substitution.ofNames_equation,substitution_equation_identity]
    exact hl
  · refine ⟨fun _ _ _ => rfl,?_⟩
    intro l hl
    obtain rfl : l = theory.law () := hl
    rfl

/-- 元の図式が偽の式を満たさず、名前の恒等対応も許可条件に違反する。 -/
theorem rejects :
    ¬ DomainTest.valid pair (fun _ => {fails}) false diagram ∧
    ¬ DomainTest.Permitted pair (fun b => {if b then theory.law () else fails}) := by
  have hn : ¬ fails.holds integerQuantity :=
    fun h => Int.one_ne_zero (LinearMap.congr_fun h (1 : ℤ))
  refine ⟨fun h => hn (h.2 fails rfl),?_⟩
  intro h
  have e : fails.rename (.identity quantitySignature) = theory.law () :=
    h (homOfLE (show false ≤ true by decide)) fails rfl
  rw [← Substitution.ofNames_equation,substitution_equation_identity] at e
  apply hn
  rw [e]
  rfl

end SHIGURE.Transport.Exact.Integer
