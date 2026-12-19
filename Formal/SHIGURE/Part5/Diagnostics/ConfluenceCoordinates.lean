import Formal.SHIGURE.Part5.Diagnostics.ConfluenceIndex

/-!
# 命題16.10　一つの交差ごとの可視セルと関数座標

## Implementation notes

交差の座標をセルごとに並べ直すと、増大から有限個の交差までを同じ線形同型で扱える。各次数で重複したセル名をまとめてしまうと交代微分に必要な添字が失われる。
-/

open CategoryTheory Finset
open scoped Classical
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι : Type u} [Fintype ι] {T : Type*} {K : Cells.{v}} (U : Support K T)
  (h : U.FaceMono) (A : ι → Set T) (n : ℕ)

variable {X : Type*} (p : X → Set T) (Λ : Type r) [CommRing Λ]

/-- 命題16.10 の n 重交差の関数をセルごとに表示する。 -/
def coords : (Occurrence p A n → Λ) ≃ₗ[Λ] Sections (fun x => blocks A (p x)) n Λ :=
  LinearEquiv.piCurry Λ (fun x (_ : Index (blocks A (p x)) n) => Λ)

/-- 命題16.10 の交代微分。交差ごとの関数の同じセルでの値を用いる。 -/
def alternating [LinearOrder ι] :
    (Occurrence p A n → Λ) →ₗ[Λ] (Occurrence p A (n+1) → Λ) :=
  (coords A (n+1) p Λ).symm.toLinearMap.comp
    ((horizontal _ n Λ).comp (coords A n p Λ).toLinearMap)

/-- 命題16.10 の交代微分の値はセルごとの交代和になる。 -/
theorem alternating_apply [LinearOrder ι] (z : Occurrence p A n → Λ)
    (x : X) (S : Index (blocks A (p x)) (n+1)) :
    alternating A n p Λ z ⟨x,S⟩ =
      delta (blocks A (p x)) n Λ (fun s => z ⟨x,s⟩) S := rfl

end SHIGURE.Diagnostic.Confluence
