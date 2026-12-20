import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Union
import Formal.SHIGURE.Part5.Diagnostics.GlueComparison

/-!
# 例20.15　大域比較と定理20.14 の支持比較

## Implementation notes

和集合上で定理16.24 が作る比較について、唯一のラベルを外した後の
複体の射まで同定する。粗い側の H¹ が零であることには依存せず、
両者で同じ命題16.2 の原始対応を使っていることから可換性を得る。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic Diagnostic.Gluing
universe u v w r
noncomputable section

/-- 例20.15 の支持の一致による複体同型は同じ原始対応が誘導する比較と可換。 -/
theorem sameIso_map {K M : Cells.{u}} {T : Type v} {U : Type w}
    (P P' : Area K T Unit) (Q Q' : Area M U Unit) (Λ : Type r) [Field Λ]
    (e : P = P') (d : Q = Q') (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l))
    (hs' : m.MapsSupport ρ P'.support Q'.support)
    (hv' : ∀ l, Set.MapsTo ρ (P'.values l) (Q'.values l)) :
    P.map Q Λ m ρ hm hs hv ≫ (sameIso P P' Λ e ≪≫ P'.unitIso Λ).hom =
      (sameIso Q Q' Λ d ≪≫ Q'.unitIso Λ).hom ≫ Three.map (P'.component Q' Λ m ρ hm hs' hv' ()) := by
  subst P' Q'
  change P.map Q Λ m ρ hm hs hv ≫ 𝟙 _ ≫ (P.unitIso Λ).hom =
    (𝟙 _ ≫ (Q.unitIso Λ).hom) ≫ Three.map (P.component Q Λ m ρ hm hs hv ())
  rw [Category.id_comp, Category.id_comp, Area.unitIso_naturality]

namespace Cycle
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の粗い側の和集合。 -/
abbrev pointUnion := (coarseArea k).part (leftSet k ∪ rightSet k)

/-- 例20.15 の粗い側も和集合の複体は定理20.14 の全支持の複体と同型。 -/
def pointUnionIso :
    (pointUnion k).complex Λ ≅ (coarse (Set.univ : Set (C k))).cochains Λ :=
  sameIso (pointUnion k) (coarseArea k) Λ (whole_area _ _ (covers k)) ≪≫
    (coarseArea k).unitIso Λ

/-- 例20.15 の定理16.25 で使う大域比較。 -/
abbrev unionMap := (fineArea k).partMap (coarseArea k) Λ (collapse k true) (read k)
  (compatible k true) (maps k true) (maps_values k) (leftSet k ∪ rightSet k)

/-- 例20.15 の大域比較は複体の段階で定理20.14 の全支持の比較と同型。 -/
theorem unionMap_eq :
    unionMap k Λ ≫ (unionIso k Λ).hom =
      (pointUnionIso k Λ).hom ≫ (system k true).u Λ Set.univ := by
  exact sameIso_map (unionArea k) (fineArea k) (pointUnion k) (coarseArea k)
    Λ (union_eq k) (whole_area _ _ (covers k)) (collapse k true) (read k)
    (compatible k true) ((maps k true).restrict (Set.mapsTo_preimage _ _))
    (maps_values k) (maps k true) (maps_values k)

end Cycle
end
end SHIGURE.LawSupport
