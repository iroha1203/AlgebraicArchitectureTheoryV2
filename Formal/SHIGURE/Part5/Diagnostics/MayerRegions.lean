import Formal.SHIGURE.Part5.Diagnostics.MayerArea

/-!
# 定理16.24　各領域の比較錐による二つの完全列

## Implementation notes

直和比較の錐と二領域の錐の直和を複体の同型で結ぶ。二座標の式を維持し、錐の項を粗側と細側に分けて完全性を示した結果をこの同型に沿って移す。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CategoryTheory.Limits HomologicalComplex CochainComplex
namespace Area
variable (P : Area K T I) (Q : Area M U I) (Λ : Type r) [CommRing Λ]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (X Y : Set U)
/-- 定理16.24 の中央にある二つの比較錐を並べる同型。 -/
abbrev regionIso := coneSum (P.partMap Q Λ m ρ hm hs hv X) (P.partMap Q Λ m ρ hm hs hv Y)

/-- 定理16.24 の比較錐での式(16.24a)。中項は各領域の比較錐の直和。 -/
def regions : ShortComplex (CochainComplex (ModuleCat.{max i u r} Λ) ℤ) :=
  let S := coneRow (P.rowMap Q Λ m ρ hm hs hv X Y)
  let e := P.regionIso Q Λ m ρ hm hs hv X Y
  ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by
    rw [Category.assoc, Iso.hom_inv_id_assoc, S.zero])

/-- 定理16.24 の錐の制限は二座標の制限から得る。 -/
theorem regions_f :
    (P.regions Q Λ m ρ hm hs hv X Y).f =
      (coneRow (P.rowMap Q Λ m ρ hm hs hv X Y)).f ≫
        (P.regionIso Q Λ m ρ hm hs hv X Y).hom := rfl

/-- 定理16.24 の錐の差制限は二座標の差制限から得る。 -/
theorem regions_g :
    (P.regions Q Λ m ρ hm hs hv X Y).g =
      (P.regionIso Q Λ m ρ hm hs hv X Y).inv ≫
        (coneRow (P.rowMap Q Λ m ρ hm hs hv X Y)).g := rfl

/-- 定理16.24 の比較錐の短完全性。二行の式(16.24a) と比較の可換性を使う。 -/
theorem regions_short : (P.regions Q Λ m ρ hm hs hv X Y).ShortExact := by
  let e := P.regionIso Q Λ m ρ hm hs hv X Y
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (S₁ := coneRow (P.rowMap Q Λ m ρ hm hs hv X Y)) (Iso.refl _) e (Iso.refl _) ?_ ?_)
    (coneRow_short (Q.short Λ X Y) (P.short Λ _ _) (P.rowMap Q Λ m ρ hm hs hv X Y))
  · rw [Iso.refl_hom, Category.id_comp, regions_f]
  · rw [Iso.refl_hom, Category.comp_id, regions_g]
    exact e.hom_inv_id_assoc _

/-- 定理16.24 の各領域の比較錐に付随する式(16.24b)。 -/
theorem regions_long (n : ℤ) :
    let S := P.regions Q Λ m ρ hm hs hv X Y
    let δ := connecting (P.regions_short Q Λ m ρ hm hs hv X Y) n
    Function.Exact (homologyMap S.f n).hom (homologyMap S.g n).hom ∧
    Function.Exact (homologyMap S.g n).hom δ.hom ∧
    Function.Exact δ.hom (homologyMap S.f (n+1)).hom :=
  long_exact (P.regions_short Q Λ m ρ hm hs hv X Y) n

end Area

end SHIGURE.Diagnostic.Gluing
