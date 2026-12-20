import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Single
import Formal.SHIGURE.Part5.Diagnostics.GlueMap

/-!
# 例20.15　定数関数の類と制限

## Implementation notes

各連結領域の座標は定数関数の類を使う。制限先には連結性を課さないので、
交差が二点である場合も、座標ごとの値が等しいことを直接得られる。
-/

namespace SHIGURE.LawSupport

open Diagnostic Diagnostic.Gluing HomologicalComplex
universe u v w r
noncomputable section
variable {K M : Cells.{u}} {T : Type v} {U : Type w}
    (P : Area K T Unit) (Λ : Type r) [Field Λ]

/-- 例20.15 の連結なグラフで定数関数が零次の閉元を尽くす。 -/
theorem constant_bijective (K : Cells.{u}) (v : K.V)
    (h : ∀ (x : K.V → Λ), K.d0 Λ x = 0 → ∀ w, x w = x v) :
    Function.Bijective (constantVertex K Λ) :=
  ⟨fun _ _ e => congrFun (congrArg Subtype.val e) v,
    fun x => ⟨x.val v, Subtype.ext (funext (h x.val x.property)).symm⟩⟩

/-- 例20.15 で定数から対応する零次の類を作る射。 -/
def constantClass : Λ →ₗ[Λ] (P.complex Λ).homology 0 :=
  (singleClass P Λ).toLinearMap.comp (constantVertex (P.cells ()) Λ)

/-- 例20.15 の連結な領域での零次座標の同型。 -/
def regionCoord (h : Function.Bijective (constantVertex (P.cells ()) Λ)) :
    Λ ≃ₗ[Λ] (P.complex Λ).homology 0 :=
  (LinearEquiv.ofBijective (constantVertex (P.cells ()) Λ) h).trans (singleClass P Λ)

/-- 例20.15 の連結な領域で座標 c は定数 c の類を示す。 -/
theorem regionCoord_apply (h : Function.Bijective (constantVertex (P.cells ()) Λ)) (c : Λ) :
    regionCoord P Λ h c = constantClass P Λ c := rfl

/-- 例20.15 の制限・比較に使う定数関数の自然性。連結性を仮定しない。 -/
theorem constantClass_map (Q : Area M U Unit) (m : CellMap K M) (ρ : T → U)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (c : Λ) :
    homologyMap (P.map Q Λ m ρ hm hs hv) 0 (constantClass Q Λ c) = constantClass P Λ c := by
  change homologyMap (P.map Q Λ m ρ hm hs hv) 0
    (singleClass Q Λ (constantVertex _ Λ c)) = singleClass P Λ (constantVertex _ Λ c)
  rw [singleClass_apply, singleClass_apply, homologyMap_classOf]
  apply congrArg (classOf _ 0)
  apply Subtype.ext
  rw [mapCocycle_val]
  funext l i
  exact CellMap.shortMap_τ₁_apply _ Λ (hm.visibleMap P.mono Q.mono hs (hv l))
    (fun _ => c) i

end
end SHIGURE.LawSupport
