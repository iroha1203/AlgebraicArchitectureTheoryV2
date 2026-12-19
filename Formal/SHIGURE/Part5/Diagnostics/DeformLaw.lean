import Formal.SHIGURE.Part5.Diagnostics.DeformRoute

/-!
# 定理16.22　混合列の計算規則と Law ごとの不変性

## Implementation notes

十分な細分と基本変形を同じ鎖写像の型で合成し、列全体を双対化する。制限した入力の可視セル系に戻すことで、定義16.1 の各成分で結論を読める。
-/

open CategoryTheory
universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

namespace Route
variable (Λ : Type r) [CommRing Λ] (a : Option (Label D.value))

/-- 定理16.22 の混合列の空列での計算式。 -/
theorem both_nil (p : Stage.{u,v,s,t,j} D) :
    both Λ (nil.{u,v,w,s,t,j} p) a = (Strong.ident (p.selected a) Λ).both := rfl

/-- 定理16.22 の基本変形を先頭とする場合の計算式。 -/
theorem both_move {W : Support L p.T} (d : Basic.{u,v,w} p.P.support W)
    (tail : Route.{u,v,w,s,t,j} (p.move d) z) :
    both Λ (move d tail) a = (p.moveBoth Λ d a).trans (tail.both Λ a) := rfl

/-- 定理16.22 の細分を先頭とする場合の計算式。 -/
theorem both_refine {F : Type v} (q : S → F) (h : Function.Surjective q)
    (ρ : F → p.T) (e : p.P.q = ρ ∘ q) (tail : Route.{u,v,w,s,t,j} (p.finer q h ρ e) z) :
    both Λ (refine q h ρ e tail) a = (p.finerBoth Λ q h ρ e a).trans (tail.both Λ a) := rfl

/-- 定理16.22 の細分の逆を先頭とする場合の計算式。 -/
theorem both_back {F : Type v} (q : S → F) (h : Function.Surjective q)
    (ρ : F → p.T) (e : p.P.q = ρ ∘ q) (tail : Route.{u,v,w,s,t,j} p z) :
    both Λ (back q h ρ e tail) a = (p.finerBoth Λ q h ρ e a).symm.trans (tail.both Λ a) := rfl

variable (d : Route.{u,v,w,s,t,j} p z)

/-- 定理16.22 の任意の混合列で指定した領域の全セルの比較。 -/
def regionBoth :
    Both (p.P.support.visible p.P.mono p.A) (z.P.support.visible z.P.mono z.A) Λ :=
  d.both Λ none

/-- 定理16.22 の任意の混合列で各 Law 値の実際の可視部分系を比較する。 -/
def lawBoth (l : Label D.value) :
    Both ((p.P.restrict p.A).visible l) ((z.P.restrict z.A).visible l) Λ :=
  p.selected_some l ▸ z.selected_some l ▸ d.both Λ (some l)

/-- 定理16.22 の各 Law 値でのコチェインの双対ホモトピー同値。 -/
def lawEquiv (l : Label D.value) :=
  (d.lawBoth Λ l).pullEquiv

/-- 定理16.22 の任意の混合列で定義16.1 の各 Law 成分の全次数を保つ。 -/
def lawIso (l : Label D.value) (n : ℤ) :
    (((p.P.restrict p.A).visible l).cochains Λ).homology n ≅
      (((z.P.restrict z.A).visible l).cochains Λ).homology n :=
  (d.lawEquiv Λ l).toHomologyIso n

end Route

end SHIGURE.Diagnostic.Deformation
