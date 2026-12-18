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

/-- 同じ式を一方で必須、もう一方で導出とする図式。 -/
def marked (b : Bool) : TensorTest.Equations ℤ (DomainTest.core quantitySignature) where
  fullDomain := ⟨inferInstanceAs (IsEmpty PEmpty),inferInstanceAs (IsEmpty PEmpty)⟩
  LawName := { _i : Unit // b = false }
  law _ := equation (.quantity ()) (.quantity ())

/-- 宣言は両側で一つ。元で必須の式は先で反射律から導出する。 -/
def markedBook : TensorTest.Book marked where
  index := (CategoryTheory.Functor.const _).obj Unit
  statement _ _ := equation (.quantity ()) (.quantity ())
  required _ := ⟨Subtype.val,Subtype.val_injective⟩
  original _ _ := rfl
  derived b := { _i | b = true }
  separate _ i h := Bool.noConfusion (i.property.symm.trans h)
  proof _ _ _ := ⟨_,.refl _⟩

/-- 必須を反射律による導出に移すとき、もとの式の支持は保たれる。 -/
theorem marked_preserves {a b : Bool} (f : a ⟶ b) :
    markedBook.Preserves (a := a) (b := b) (.identity _) (markedBook.index.map f) := by
  intro i t ht
  change t.move (.identity _) id ∈ markedBook.support b i
  rw [TensorTest.Entry.move_id]
  cases a <;> cases b <;> cases t <;>
    simp [TensorTest.Book.support,TensorTest.Book.entry,markedBook,ProofTree.support,lawSupport,
      expressionSupport, equation, Set.mem_image, marked,TensorTest.Equations.presentation] at ht ⊢ <;>
    exact ht

/-- 全域式の表示を名前と支持の条件付きで許可圏に載せる。 -/
def book : DomainTest.PresentationData pair marked where
  toBook := markedBook
  preserves := marked_preserves
  translated _ _ := ⟨_,.refl _⟩
  written _ _ := by
    let q : TensorLaw ℤ (DomainTest.core quantitySignature) := equation (.quantity ()) (.quantity ())
    change q.rename (.identity _) = q
    exact (Substitution.ofNames_equation _ q).symm.trans (substitution_equation_identity q)

/-- 相手側に必須式が一つもない場合でも許可射に沿って引き戻せる。 -/
theorem accepts :
    IsEmpty (marked true).LawName ∧ DomainTest.valid pair marked true diagram ∧
      DomainTest.valid pair marked false
        ((DomainTest.pull pair marked book (homOfLE (show false ≤ true by decide))).obj
          ⟨diagram,⟨fun _ _ _ => rfl,fun _ => rfl⟩⟩).obj :=
  ⟨⟨fun i => Bool.noConfusion i.property⟩,⟨fun _ _ _ => rfl,fun _ => rfl⟩,
    ((DomainTest.pull pair marked book (homOfLE (show false ≤ true by decide))).obj
      ⟨diagram,⟨fun _ _ _ => rfl,fun _ => rfl⟩⟩).property⟩

/-- 図式に恒等と零の等式を要求する。 -/
def impossible : TensorTest.Equations ℤ (DomainTest.core quantitySignature) :=
  ⟨(marked false).fullDomain,Unit,fun _ => equation (.id (.sort ())) (.zero _ _)⟩

/-- 元の図式は偽のテンソル式を満たさない。 -/
theorem rejects : ¬ DomainTest.valid pair (fun _ => impossible) false diagram := by
  intro h
  exact Int.one_ne_zero (LinearMap.congr_fun (h.2 ()) (1 : ℤ))

end SHIGURE.Transport.Exact.Integer
