import Formal.SHIGURE.Part5.Diagnostics.ConfluenceNatural
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceAlternating

/-!
# 命題16.10　多重合流の有限 Mayer–Vietoris 複体

## Implementation notes

交差の個数とセル次数の二つの微分を、診断複体を項とするコチェイン複体にまとめる。完全性にはセルごとの縮約を用いる。異なるセルでは縮約が異なり得るため、縮約を診断複体の射とは仮定しない。
-/

open CategoryTheory Finset
open scoped Classical
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι : Type u} [Fintype ι] {T : Type*} {K : Cells.{v}} (U : Support K T)
  (h : U.FaceMono) (A : ι → Set T) (n : ℕ)

variable [LinearOrder ι] (Λ : Type r) [CommRing Λ]

/-- 命題16.10 の n 重交差から n+1 重交差への診断複体の射。 -/
def differential :
    (intersections U h A n).cochains Λ ⟶ (intersections U h A (n+1)).cochains Λ :=
  Three.map (alternatingMap U h A n Λ)

/-- 命題16.10 の交代制限を二回施すと診断複体の射として零になる。 -/
theorem differential_comp :
    differential U h A n Λ ≫ differential U h A (n+1) Λ = 0 := by
  apply Three.hom_ext
  · exact ModuleCat.hom_ext (LinearMap.ext (alternating_alternating A n U.v Λ))
  · exact ModuleCat.hom_ext (LinearMap.ext (alternating_alternating A n U.e Λ))
  · exact ModuleCat.hom_ext (LinearMap.ext (alternating_alternating A n U.f Λ))

/-- 命題16.10 の多重合流。交差の個数を次数に取り、和集合を零次に置く。 -/
def mayerVietoris :
    CochainComplex (CochainComplex (ModuleCat.{max u v r} Λ) ℤ) ℕ :=
  CochainComplex.of (fun n => (intersections U h A n).cochains Λ)
    (fun n => differential U h A n Λ) (fun n => differential_comp U h A n Λ)

/-- 命題16.10 の各項はすべての n 重交差の診断コチェインからなる。 -/
theorem mayerVietoris_X :
    (mayerVietoris U h A Λ).X n = (intersections U h A n).cochains Λ := rfl

/-- 命題16.10 の各項間の微分は交代制限である。 -/
theorem mayerVietoris_d :
    (mayerVietoris U h A Λ).d n (n+1) = differential U h A n Λ :=
  CochainComplex.of_d _ _ _ n

end SHIGURE.Diagnostic.Confluence
