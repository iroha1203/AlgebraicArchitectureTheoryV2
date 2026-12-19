import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 系14.10a　原始読み取りと演算の共役

## Implementation notes

有限式の節ごとに独立な値の座標を与える。葉を新しい固定同定付き
記録で読むには同定付き記録の逆対応を使う。演算は入力と出力の
値の同型によって共役する。最後に設定14.9(3) を導く。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Evaluation

variable {X : Type u} [Category.{v} X] {Y : Type i} [Category.{k} Y]
    {E : Type m} {E' : Type n}

/-- 出力以外の各節の値型とその座標。 -/
def Layout : {E : Type m} → Formula X E → Type (max (m+1) (n+1))
  | _,.leaf _ => PUnit
  | _,.node (A := A) _ args => ∀ j, Σ T : Type n, (A j ≃ T) × Layout (args j)

/-- 内部の型名を変えない標準的な選択。 -/
def standard : {E : Type m} → (t : Formula X E) → Layout.{u,v,m,m} t
  | _,.leaf _ => PUnit.unit
  | _,.node (A := A) _ args => fun j => ⟨A j,Equiv.refl _,standard (args j)⟩

variable (G : X ≌ Y)

/-- 原始読み取りの値と固定同定を同じ完全対応で運ぶ。 -/
def leaf (r : X ⥤ Discrete E) (t : E ≃ E') : Y ⥤ Discrete E' :=
  G.inverse ⋙ r ⋙ Discrete.functor (fun x => Discrete.mk (t x))

/-- 完全対応の単位を葉の同型不変性に適用する。 -/
theorem read (r : X ⥤ Discrete E) (t : E ≃ E') (x : X) :
    ((leaf G r t).obj (G.functor.obj x)).as = t (r.obj x).as :=
  congrArg t (Discrete.eq_of_hom (r.map (G.unitIso.inv.app x)))

/-- 原始読み取りと各演算を運んで得た対応先の式。 -/
def move : {E : Type m} → (t : Formula X E) → Layout.{u,v,m,n} t →
    {E' : Type n} → (E ≃ E') → Formula Y E'
  | _,.leaf r,_,_,j => .leaf (leaf G r j)
  | _,.node op args,l,_,j => .node (A := fun i => (l i).1)
    (fun y => j (op fun i => (l i).2.1.symm (y i)))
    (fun i => move (args i) (l i).2.2 (l i).2.1)

/-- 全ての葉と演算の可換性を原始データの共役から導く。 -/
theorem respects (t : Formula X E) (l : Layout.{u,v,m,n} t) (j : E ≃ E') :
    Formula.Respects G.functor t (move G t l j) j := by
  induction t generalizing E' with
  | leaf r => exact .leaf (read G r j)
  | node op args ih =>
    rw [move]
    refine .node (fun i => (l i).2.1) (fun i => ih i (l i).2.2 (l i).2.1) ?_
    intro x
    simp

end Evaluation
end SHIGURE.Transport.Solution.Complete
