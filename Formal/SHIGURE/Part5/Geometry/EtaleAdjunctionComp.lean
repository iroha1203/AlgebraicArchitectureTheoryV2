import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# 付録D.2　順像の合成から逆像の合成への移送

## Implementation notes

二段の順像と合成の順像が自然同型であるとき、左随伴の一意性による逆像の同型を使う。
任意の比較射について二段の移送の随伴像を計算し、順像上での確認だけで済むようにする。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.SmallEtale

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D} {L : C ⥤ E} {R : E ⥤ C}
  (a : F ⊣ G) (b : H ⊣ I) (c : L ⊣ R) (e : I ⋙ G ≅ R)

/-- 付録D.2 の連続関手の順像の合成同型から得られる左随伴の合成同型。 -/
def leftComp : F ⋙ H ≅ L :=
  ((a.comp b).ofNatIsoRight e).leftAdjointUniq c

/-- 付録D.2 の合成則を随伴に移した判定。二段の順像での可換性を照合する。 -/
theorem leftComp_eq {X : C} {Y : D} {Z : E}
    (p : F.obj X ⟶ Y) (q : H.obj Y ⟶ Z) (r : L.obj X ⟶ Z)
    (h : a.homEquiv X Y p ≫ G.map (b.homEquiv Y Z q) ≫ e.hom.app Z = c.homEquiv X Z r) :
    H.map p ≫ q = (leftComp a b c e).hom.app X ≫ r := by
  let d := (a.comp b).ofNatIsoRight e
  apply (d.homEquiv X Z).injective
  rw [d.homEquiv_naturality_right _ r, leftComp, Adjunction.homEquiv_leftAdjointUniq_hom_app d c]
  change d.homEquiv X Z _ = c.homEquiv X Z r
  dsimp only [d, Adjunction.ofNatIsoRight]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (a.comp b).homEquiv X Z _ ≫ e.hom.app Z = _
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (b.homEquiv _ _ (H.map p ≫ q)) ≫ e.hom.app Z = _
  rw [b.homEquiv_naturality_left,
    a.homEquiv_naturality_right, Category.assoc, h]

end SHIGURE.SmallEtale
