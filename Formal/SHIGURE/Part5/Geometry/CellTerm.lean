import Formal.SHIGURE.Part5.Diagnostics.ThreeMap
import Formal.SHIGURE.Part5.Diagnostics.Cells
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Category.Preorder

/-!
# 構成16.8・D.7　セルごとの有限直和と制限

## Implementation notes

各読み出しについて、支持を小さくするときの制限を反変関手とする。
先に茎を取ると層の射の等式が残るため、有限直和への射影を使い層の圏で直接計算する。
同じ計算をスペクトル根にも使えるよう、値域には有限直和を持つ前加法圏を取る。
-/

open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w
namespace SHIGURE.Diagnostic.CellSheaf

variable {S L : Type u} {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
  [Finite L] (F : L → (Set S)ᵒᵖ ⥤ C)

variable {I : Type*} [Finite I] (a : I → Set S)

/-- 構成16.8 のセルと読み出しで添字付けた対象の族。 -/
abbrev entries (i : I × L) := (F i.2).obj (op (a i.1))

/-- 構成16.8 の各次数の項。セルと添字の有限性により直和と直積が一致する。 -/
abbrev term := ⨁ entries F a

/-- 構成16.8 のセル・式への射影。 -/
abbrev proj (i : I) (l : L) : term F a ⟶ (F l).obj (op (a i)) :=
  biproduct.π (entries F a) (i,l)

/-- 構成16.8 のセル成分をさらに支持の部分集合へ制限する。 -/
def read (i : I) (l : L) {V : Set S} (e : V ⊆ a i) :
    term F a ⟶ (F l).obj (op V) :=
  proj F a i l ≫ (F l).map (homOfLE e).op

/-- 構成16.8 の成分制限を与える射影と制限の合成。 -/
theorem read_eq (i : I) (l : L) {V : Set S} (e : V ⊆ a i) :
    read F a i l e = proj F a i l ≫ (F l).map (homOfLE e).op := rfl

/-- 構成16.8 の二段の制限を直接の制限にまとめる。 -/
theorem read_map (i : I) (l : L) {V W : Set S} (e : V ⊆ a i) (d : W ⊆ V) :
    read F a i l e ≫ (F l).map (homOfLE d).op = read F a i l (d.trans e) := by
  rw [read_eq, read_eq, Category.assoc, ← Functor.map_comp]
  rfl

/-- 構成16.8 の同じセルへの制限は、そのセルに至る経路に依存しない。 -/
theorem read_congr {i j : I} (l : L) {V : Set S} (e : V ⊆ a i) (d : V ⊆ a j)
    (p : i = j) : read F a i l e = read F a j l d := by
  subst j
  rfl

/-- 構成16.8 の直和への射は全成分の射影で決まる。 -/
theorem ext {X : C} {f g : X ⟶ term F a}
    (e : ∀ i l, f ≫ proj F a i l = g ≫ proj F a i l) : f = g :=
  biproduct.hom_ext _ _ fun il => e il.1 il.2

end SHIGURE.Diagnostic.CellSheaf
