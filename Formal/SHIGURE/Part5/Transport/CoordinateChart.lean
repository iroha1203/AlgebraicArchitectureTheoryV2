import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ExactAdjunction
import Mathlib.CategoryTheory.Pi.Basic

/-!
# 構成14.4　座標選択の入力と標準輸送との比較

## Implementation notes

担体の圏で各 sort の同型を独立に指定する。固定係数への制限だけを課し、
束ねた同型が保存する原始式やモデルの存在は前提に含めない。
順方向と逆方向の表示を独立に選び、実際の標準射から比較を与える。
-/

open CategoryTheory Opposite
universe u v w j h c d
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I S : Type u} {C : Type c} [Category.{d} C]

/-- 同じ種類の担体の族と固定係数を動かさない同型。 -/
structure Chart (s : I → S) (A : S → C) where
  /-- 選び直した担体の族。 -/
  Y : S → C
  /-- 各 sort ごとの座標。 -/
  t : ∀ i, A i ≅ Y i
  /-- 固定した担体の同定。 -/
  same : ∀ i, A (s i) = Y (s i)
  /-- 固定した担体で恒等。 -/
  fixed : ∀ i, (t (s i)).hom = eqToHom (same i)

/-- 各係数での恒等性は係数族の圏での恒等性になる。 -/
theorem Chart.identity {s : I → S} {A : S → C} (x : Chart s A) :
    (fun i => (x.t (s i)).hom : A ∘ s ⟶ x.Y ∘ s) = eqToHom (funext x.same) := by
  funext i
  refine (x.fixed i).trans ?_
  exact (show ∀ {U V : I → C} (p : U = V), eqToHom (congrFun p i) =
    (eqToHom p) i from by intro U V p; cases p; rfl) (show A ∘ s = x.Y ∘ s from funext x.same)

namespace Row

variable {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M)
  (G : Carrier M C) (N : C) {a b : J} (e : a ≅ b)

/-- 標準再添字づけの後に選び直した各対象の実現同型。 -/
abbrev Changes := ∀ X : (D.fixedProjection G N).Fiber a,
  D.FixedCoordinates G b (D.canonical X.val.val (eqToIso X.property ≪≫ e)).obj.fiber

/-- 標準表示から新しい座標表示への自然同型。 -/
def comparison (t : D.Changes G N e) :
    (D.fixedTransport G N e).functor ≅ (D.fixedChosen G N e t).functor :=
  (D.fixedStandard G N e).compareIso (D.fixedChosen G N e t)

/-- 座標を独立に選んだ順逆関手の随伴同値。 -/
def equivalence (t : D.Changes G N e) (z : D.Changes G N e.symm) :
    (D.fixedProjection G N).Fiber a ≌ (D.fixedProjection G N).Fiber b :=
  (D.fixedChosen G N e t).equivalence (D.fixedChosen G N e.symm z)

end Row
end SHIGURE.Transport.Exact
