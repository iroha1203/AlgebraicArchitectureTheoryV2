import Mathlib.CategoryTheory.Discrete.Basic

/-!
# 設定14.9　固定同定を入力に含める有限評価式

## Implementation notes

比較で値の変わらない原始読み取りを離散圏への関手で表す。
各節の入力は有限個で、入力ごとに値の型を選べる。葉の値型も
最終出力型も係数変更に伴って変わり得る。
-/

open CategoryTheory
universe u v w u' v' w'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type w} {E' : Type w'}

/-- 葉が原始読み取りである有限式。 -/
inductive Formula (C : Type u) [Category.{v} C] : Type w → Type (max u v (w+1)) where
  /-- 固定同定を含む対象で評価でき、比較によって値が変わらない葉。 -/
  | leaf {E : Type w} (read : C ⥤ Discrete E) : Formula C E
  /-- 型の異なる有限個の値への演算。零引数の場合も含む。 -/
  | node {n : ℕ} {A : Fin n → Type w} {E : Type w}
      (op : ((i : Fin n) → A i) → E) (args : ∀ i, Formula C (A i)) : Formula C E

namespace Formula

/-- 指定された同定付き記録での値。 -/
def eval : {E : Type w} → Formula C E → C → E
  | _,.leaf r,x => (r.obj x).as
  | _,.node op a,x => op fun i => (a i).eval x

/-- 原始読み取りの評価。 -/
theorem eval_leaf (r : C ⥤ Discrete E) (x : C) : (leaf r).eval x = (r.obj x).as := rfl

/-- 演算を一つ適用した評価。 -/
theorem eval_node {n : ℕ} {A : Fin n → Type w} (op : ((i : Fin n) → A i) → E)
    (a : ∀ i, Formula C (A i)) (x : C) :
    (node op a).eval x = op (fun i => (a i).eval x) := rfl

/-- 任意の比較射で式の評価が変わらない。 -/
theorem invariant (t : Formula C E) {x y : C} (f : x ⟶ y) : t.eval x = t.eval y := by
  induction t with
  | leaf r => exact Discrete.eq_of_hom (r.map f)
  | node op a ih => exact congrArg op (funext ih)

/-- 構成8.8 で要求される離散値の関手。 -/
def evaluation (t : Formula C E) : C ⥤ Discrete E where
  obj x := .mk (t.eval x)
  map f := eqToHom (congrArg Discrete.mk (t.invariant f))

/-- 関手が返す値は元の式の評価。 -/
theorem evaluation_obj (t : Formula C E) (x : C) : (t.evaluation.obj x).as = t.eval x := rfl

/-- 設定14.9(3) で検査する可換式。葉と個々の演算にだけ条件を課す。 -/
inductive Respects (F : C ⥤ D) : {E : Type w} → {E' : Type w'} →
    Formula C E → Formula D E' → (E → E') → Prop where
  /-- 原始読み取りの値を運ぶ。 -/
  | leaf {E : Type w} {E' : Type w'} {r : C ⥤ Discrete E} {s : D ⥤ Discrete E'}
      {j : E → E'} (h : ∀ x, (s.obj (F.obj x)).as = j (r.obj x).as) :
      Respects F (.leaf r) (.leaf s) j
  /-- 各入力の値写像を使って演算の出力を運ぶ。 -/
  | node {n : ℕ} {A : Fin n → Type w} {B : Fin n → Type w'} {E : Type w} {E' : Type w'}
      {op : ((i : Fin n) → A i) → E} {op' : ((i : Fin n) → B i) → E'}
      {a : ∀ i, Formula C (A i)} {b : ∀ i, Formula D (B i)} {j : E → E'}
      (k : ∀ i, A i → B i) (h : ∀ i, Respects F (a i) (b i) (k i))
      (comm : ∀ x, op' (fun i => k i (x i)) = j (op x)) :
      Respects F (.node op a) (.node op' b) j

variable {F : C ⥤ D} {t : Formula C E} {t' : Formula D E'} {j : E → E'}

/-- 定理14.10 の評価輸送式。固定同定も含めた入力全体で証明する。 -/
theorem Respects.eval_map (h : Respects F t t' j) (x : C) :
    t'.eval (F.obj x) = j (t.eval x) := by
  induction h with
  | leaf h => exact h x
  | node k _ comm ih =>
    rw [eval_node,eval_node]
    exact (congrArg _ (funext ih)).trans (comm _)

/-- 評価輸送式を構成8.8 で用いる自然同型として読む。 -/
def comparison (h : Respects F t t' j) :
    F ⋙ t'.evaluation ≅ t.evaluation ⋙ Discrete.functor (fun x => Discrete.mk (j x)) :=
  NatIso.ofComponents (fun x => eqToIso (congrArg Discrete.mk (h.eval_map x)))
    (fun _ => Subsingleton.elim _ _)

end Formula
end SHIGURE.Transport.Solution
