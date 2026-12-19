import Mathlib.CategoryTheory.Types.Basic
import Formal.SHIGURE.Part5.Transport.SolutionFormula

/-!
# 設定14.9(4)　有限式の全ての値写像

## Implementation notes

各節の値を底の圏上の関手で与える。原始読み取りから最終出力まで
各節の値写像に自然性を課すため、出力を捨てる演算の下でも葉の条件が残る。
異なる宇宙の値を比較できるように成分で可換式を書く。
-/

open CategoryTheory
universe b h u v w u' v' w'
noncomputable section
namespace SHIGURE.Transport.Solution.Formula

variable {B : Type b} [Category.{h} B] {X : B → Type u} {Y : B → Type u'}
    [∀ a, Category.{v} (X a)] [∀ a, Category.{v'} (Y a)]
    {E : B ⥤ Type w} {E' : B ⥤ Type w'}

/-- 各値写像の制限および係数変更との可換式。 -/
def Natural {E : B ⥤ Type w} {E' : B ⥤ Type w'} (j : ∀ a, E.obj a → E'.obj a) : Prop :=
  ∀ {a b : B} (f : a ⟶ b) (x : E.obj a), E'.map f (j a x) = j b (E.map f x)

/-- 指定した各値関手と値写像を保持する木。演算の出力が一定でも
各入力でどの写像を選んだかを記録する。 -/
inductive Values (B : Type b) [Category.{h} B] : Type (max b h (w+1) (w'+1)) where
  /-- 一つの値写像とその直下の有限個の入力。葉では入力は零個。 -/
  | node {n : ℕ} (E : B ⥤ Type w) (E' : B ⥤ Type w')
      (j : ∀ a, E.obj a → E'.obj a) (children : Fin n → Values B)

/-- 全ての節で同じ底の射に関して自然な、原始式の輸送条件。 -/
inductive Aligned
    (U : ∀ {a b : B}, (a ⟶ b) → X a ⥤ X b)
    (V : ∀ {a b : B}, (a ⟶ b) → Y a ⥤ Y b) (F : ∀ a, X a ⥤ Y a) :
    {E : B ⥤ Type w} → {E' : B ⥤ Type w'} →
    (∀ a, Formula (X a) (E.obj a)) → (∀ a, Formula (Y a) (E'.obj a)) →
    (∀ a, E.obj a → E'.obj a) → Values.{b,h,w,w'} B → Prop where
  /-- 葉の値写像が各文脈で読み取りを運び、底の射とも可換。 -/
  | leaf {E : B ⥤ Type w} {E' : B ⥤ Type w'}
      {r : ∀ a, X a ⥤ Discrete (E.obj a)} {s : ∀ a, Y a ⥤ Discrete (E'.obj a)}
      {j : ∀ a, E.obj a → E'.obj a}
      (values : Natural (E := E) (E' := E') j)
      (left : ∀ {a b} (f : a ⟶ b) x, ((r b).obj ((U f).obj x)).as = E.map f ((r a).obj x).as)
      (right : ∀ {a b} (f : a ⟶ b) x, ((s b).obj ((V f).obj x)).as = E'.map f ((s a).obj x).as)
      (read : ∀ a x, ((s a).obj ((F a).obj x)).as = j a ((r a).obj x).as) :
      Aligned (@U) (@V) F (E := E) (E' := E') (fun a => .leaf (r a)) (fun a => .leaf (s a)) j
        (.node E E' j (n := 0) Fin.elim0)
  /-- 演算の入力すべてに同じ条件を再帰的に課す。 -/
  | node {n : ℕ} {A : Fin n → B ⥤ Type w} {A' : Fin n → B ⥤ Type w'}
      {E : B ⥤ Type w} {E' : B ⥤ Type w'}
      {op : ∀ a, ((i : Fin n) → (A i).obj a) → E.obj a}
      {op' : ∀ a, ((i : Fin n) → (A' i).obj a) → E'.obj a}
      {r : ∀ i a, Formula (X a) ((A i).obj a)}
      {s : ∀ i a, Formula (Y a) ((A' i).obj a)}
      {j : ∀ a, E.obj a → E'.obj a}
      (values : Natural (E := E) (E' := E') j)
      (k : ∀ i a, (A i).obj a → (A' i).obj a)
      {trees : Fin n → Values.{b,h,w,w'} B}
      (inputs : ∀ i, Aligned (@U) (@V) F (E := A i) (E' := A' i) (r i) (s i) (k i) (trees i))
      (left : ∀ {a b} (f : a ⟶ b) x, op b (fun i => (A i).map f (x i)) = E.map f (op a x))
      (right : ∀ {a b} (f : a ⟶ b) x, op' b (fun i => (A' i).map f (x i)) = E'.map f (op' a x))
      (comm : ∀ a x, op' a (fun i => k i a (x i)) = j a (op a x)) :
      Aligned (@U) (@V) F (E := E) (E' := E')
        (fun a => .node (op a) (fun i => r i a)) (fun a => .node (op' a) (fun i => s i a)) j
        (.node E E' j trees)

/-- 全節での自然性。演算の出力だけを検査することを防ぐ。 -/
def Values.Coherent : Values.{b,h,w,w'} B → Prop
  | .node E E' j ts => Natural (E := E) (E' := E') j ∧ ∀ i, (ts i).Coherent

/-- 各節の条件を取り出す。 -/
theorem Values.coherent_node {n : ℕ} (j : ∀ a, E.obj a → E'.obj a)
    (ts : Fin n → Values.{b,h,w,w'} B) :
    (Values.node E E' j ts).Coherent ↔
      Natural (E := E) (E' := E') j ∧ ∀ i, (ts i).Coherent := Iff.rfl

variable {U : ∀ {a b : B}, (a ⟶ b) → X a ⥤ X b}
    {V : ∀ {a b : B}, (a ⟶ b) → Y a ⥤ Y b}
    {F : ∀ a, X a ⥤ Y a} {r : ∀ a, Formula (X a) (E.obj a)}
    {s : ∀ a, Formula (Y a) (E'.obj a)} {j : ∀ a, E.obj a → E'.obj a}
    {tree : Values.{b,h,w,w'} B}
    (h : Aligned (@U) (@V) F (E := E) (E' := E') r s j tree)

include h

/-- 指定された全ての値写像が底の射と可換する。 -/
theorem Aligned.coherent : tree.Coherent := by
  induction h with
  | leaf values _ _ _ => exact ⟨values,fun i => Fin.elim0 i⟩
  | node values _ _ _ _ _ ih => exact ⟨values,ih⟩

/-- 最終出力についての可換式。 -/
theorem Aligned.output : Natural (E := E) (E' := E') j := by
  cases h with
  | leaf values _ _ _ => exact values
  | node values _ _ _ _ _ => exact values

/-- 各文脈で設定14.9(3) の有限式の条件を取り出す。 -/
theorem Aligned.at_base (a : B) : Respects (F a) (r a) (s a) (j a) := by
  induction h with
  | leaf _ _ _ read => exact .leaf (read a)
  | node _ k _ _ _ comm ih => exact .node (fun i => k i a) ih (comm a)

/-- 底の射に対する元の式の可換性も同じ節の値関手から得る。 -/
theorem Aligned.source {a b : B} (f : a ⟶ b) :
    Respects (U f) (r a) (r b) (E.map f) := by
  induction h with
  | leaf _ left _ _ => exact .leaf (left f)
  | node _ _ _ left _ _ ih => exact .node _ ih (left f)

/-- 移した式についても各節に指定した値関手を使う。 -/
theorem Aligned.target {a b : B} (f : a ⟶ b) :
    Respects (V f) (s a) (s b) (E'.map f) := by
  induction h with
  | leaf _ _ right _ => exact .leaf (right f)
  | node _ _ _ _ right _ ih => exact .node _ ih (right f)

end SHIGURE.Transport.Solution.Formula
