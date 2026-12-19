import Formal.SHIGURE.Part5.Transport.MarkedImage
import Formal.SHIGURE.Part5.Transport.Normalize

/-!
# 構成15.6　自然冪等射による比較の正規化

## Implementation notes

関手圏で定理15.4 を使うと、共役した自然変換の冪等性が従う。
同じ関手圏の Karoubi 包絡で止めると各辺の正規化が見えないため、
自然性から端点の圏への関手を作り、`observe` で各辺を圧縮する。
成分に定理15.4 の `imageIso` を指定し、自然性を圧縮前の可換式に帰着する。
-/

open CategoryTheory CategoryTheory.Idempotents

noncomputable section
namespace SHIGURE.Transport.Normalization.Marked

variable {I C : Type*} [Category I] [Category C]

/-- 構成15.6 の `compress` の補題。上下の射が Karoubi 圏の射なら、
左右の冪等射と可換な変更を圧縮しても正方形の可換性は同値。 -/
theorem compress_square_iff {X X' Y Y' : Marked C} (u : X ⟶ X') (v : Y ⟶ Y')
    (b : X.point ⟶ Y.point) (b' : X'.point ⟶ Y'.point) :
    compress u ≫ b' = b ≫ compress v ↔ u.f ≫ b'.f = b.f ≫ v.f := by
  rw [Karoubi.hom_ext_iff, Karoubi.comp_f, Karoubi.comp_f, compress_target u,
    compress_source v, Category.assoc, Karoubi.p_comp, ← Category.assoc, Karoubi.comp_p]

variable {D V : I ⥤ C}

/-- 構成15.6 の自然冪等射から作る端点の図式。各辺の可換性は自然性から得る。 -/
@[simps] def diagram (d : V ⟶ V) (h : d ≫ d = d) : I ⥤ Marked C where
  obj X := ⟨⟨V.obj X, d.app X, NatTrans.congr_app h X⟩⟩
  map f := ⟨V.map f, (d.naturality f).symm⟩
  map_id X := hom_ext (V.map_id X)
  map_comp f g := hom_ext (V.map_comp f g)

variable (a : D ≅ V) (d : V ⟶ V) (h : d ≫ d = d)

/-- 構成15.6 の共役した自然変換の成分。本文の自然同型と自己自然変換だけを使う。 -/
theorem induced_app (X : I) : (induced a d).app X = induced (a.app X) (d.app X) := rfl

/-- 構成15.6 の圧縮前の比較。共役の式から各成分が冪等射と可換なことを導く。 -/
@[simps] def diagramComparison :
    diagram (induced a d) (induced_idem a d h) ⟶ diagram d h where
  app X := ⟨a.hom.app X, by
    change (induced a d).app X ≫ a.hom.app X = a.hom.app X ≫ d.app X
    rw [induced_app]
    change (a.hom.app X ≫ d.app X ≫ a.inv.app X) ≫ _ = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]⟩
  naturality _ _ f := hom_ext (a.hom.naturality f)

/-- 構成15.6 の主構成。自然同型と自然冪等射から Karoubi 圏値の自然同型を得る。
始域の自然冪等性は定理15.4(1)、各成分の可逆性は同(3)で解消する。 -/
def naturalImageIso :
    diagram (induced a d) (induced_idem a d h) ⋙ observe C ≅ diagram d h ⋙ observe C :=
  NatIso.ofComponents (fun X => imageIso (a.app X) (d.app X) (NatTrans.congr_app h X))
    (by
      intro X Y f
      apply (compress_square_iff _ _ _ _).2
      exact (beta a d).naturality f)

/-- 構成15.6 の自然同型の成分は、与えられた自然冪等射に対する定理15.4(3) の同型。 -/
theorem naturalImageIso_app (X : I) :
    (naturalImageIso a d h).app X =
      imageIso (a.app X) (d.app X) (NatTrans.congr_app h X) := rfl

/-- 構成15.6 の自然同型の順射を本文の自然同型と自然冪等射で計算する補題。 -/
theorem naturalImageIso_hom_app_f (X : I) :
    ((naturalImageIso a d h).hom.app X).f = a.hom.app X ≫ d.app X := rfl

/-- 構成15.6 の自然同型の逆射を定理15.4 の γ の式で計算する補題。 -/
theorem naturalImageIso_inv_app_f (X : I) :
    ((naturalImageIso a d h).inv.app X).f = d.app X ≫ a.inv.app X := rfl

/-- 構成15.6 の比較の正規化関手は、自然比較の各成分を自然同型の順射の成分に送る。 -/
theorem normalize_diagramComparison_app (X : I) :
    ((normalize C).obj (Arrow.mk ((diagramComparison a d h).app X))).hom =
      (naturalImageIso a d h).hom.app X :=
  Karoubi.hom_ext _ _ (compress_target ((diagramComparison a d h).app X))

end SHIGURE.Transport.Normalization.Marked
