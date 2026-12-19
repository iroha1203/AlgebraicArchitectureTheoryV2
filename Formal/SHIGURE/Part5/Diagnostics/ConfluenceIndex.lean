import Formal.SHIGURE.Part5.Diagnostics.ConfluenceProduct
import Mathlib.Data.Finite.Sigma

/-!
# 命題16.10　全交差のセルの座標

## Implementation notes

セルとそのセルを含むブロックの部分集合を組にする。交差ごとに同じセルが別々の座標になることを保ち、同一の交差の中では点を選ぶ方法によって座標を増やさない。
-/

open CategoryTheory Finset
open scoped Classical
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι : Type u} [Fintype ι] {T : Type*} {K : Cells.{v}} (U : Support K T)
  (h : U.FaceMono) (A : ι → Set T) (n : ℕ)

/-- 命題16.10 の交差に現れるセル。n=0 では和集合のセルを一度ずつ取る。 -/
abbrev Occurrence {X : Type*} (p : X → Set T) (A : ι → Set T) (n : ℕ) :=
  Σ x, Index (blocks A (p x)) n

/-- 命題16.10 の実交差で、上位セルを含むブロックはその下位セルも含む。 -/
theorem blocks_mono {s t : Set T} (hst : s ⊆ t) : blocks A s ⊆ blocks A t := by
  intro i hi
  obtain ⟨x,hx,hA⟩ := (mem_blocks A s i).mp hi
  exact (mem_blocks A t i).mpr ⟨x,hst hx,hA⟩

/-- 命題16.10 の支持包含に沿って同じ交差の添字を保つ。 -/
def descend {X Y : Type*} {p : X → Set T} {q : Y → Set T} (f : X → Y)
    (e : ∀ x, p x ⊆ q (f x)) (x : Occurrence p A n) : Occurrence q A n :=
  let i := blocks_mono A (e x.1)
  ⟨f x.1,x.2.val,x.2.property.1.trans i,x.2.property.2.1,x.2.property.2.2.mono i⟩

/-- 命題16.10 の交差セルの一致はセル名と添字の一致で決まる。 -/
theorem occurrence_ext {X : Type*} {p : X → Set T} {x y : Occurrence p A n}
    (e : x.1 = y.1) (d : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  change x = y at e
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext d)

/-- 命題16.10 の n 重交差を集めた定義16.1 の有限セル系。 -/
def intersections : Cells.{max u v} where
  V := Occurrence U.v A n
  E := Occurrence U.e A n
  F := Occurrence U.f A n
  s := descend A n K.s h.src
  t := descend A n K.t h.tgt
  e01 := descend A n K.e01 h.first
  e02 := descend A n K.e02 h.middle
  e12 := descend A n K.e12 h.last
  v0 x := occurrence_ext A n (K.v0 x.1) rfl
  v1 x := occurrence_ext A n (K.v1 x.1) rfl
  v2 x := occurrence_ext A n (K.v2 x.1) rfl

end SHIGURE.Diagnostic.Confluence
