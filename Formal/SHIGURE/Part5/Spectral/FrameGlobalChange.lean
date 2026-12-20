import Formal.SHIGURE.Part5.Spectral.FrameGlobal

/-!
# 構成D.7・定理D.8　大域特性多項式の自然性

## Implementation notes

試験射の合成に伴う引き戻しの比較同型と、実現の同型に伴うフレームの輸送を
別々に計算する。いずれも開被覆上で係数を比較するので、幾何点だけでは検出できない
冪零元のある基底にも適用できる。変更後の階数は第6章の保存定理から得る。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies

universe u
namespace SHIGURE.Diagnostic.Spectral

variable {B T : Scheme.{u}} {M N : B.Modules} {n : ℕ} (A : End M)

/-- 定理D.8・16.32 の基底変更に用いる各因子の自然性。構成D.7 の固定階数の
有限局所自由加群層とその自己射を、任意の試験射に沿って引き戻す。 -/
theorem characteristic_map (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) (f : T ⟶ B) :
    (characteristic A hM).map f.appTop.hom =
      characteristic ((Scheme.Modules.pullback f).map A) hM.pullback := by
  obtain ⟨𝒰, he⟩ := exists_frame_cover (hM.pullback (f := f))
  apply polynomial_ext_of_openCover 𝒰
  intro i
  let g := 𝒰.f i
  let e := (he i).some
  rw [Polynomial.map_map, characteristic_frame (hM.pullback (f := f)) _ g e]
  refine (characteristic_frame hM A (g ≫ f)
    (e ≪≫ (Scheme.Modules.pullbackComp g f).app M)).trans ?_
  apply congrArg (freeChar (𝒰.X i) n)
  simp only [inFrame_eq, Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [(Scheme.Modules.pullbackComp g f).inv.naturality_assoc, Iso.hom_inv_id_app_assoc,
    Functor.comp_map]

/-- 定理D.8 の降下に用いる大域特性多項式の同型不変性。構成D.7 の固定階数を
仮定し、同じ原始式の輸送が与える自己射の可換図式を用いる。 -/
theorem characteristic_eq_of_iso (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n)
    (A' : End N) (α : M ≅ N) (h : A ≫ α.hom = α.hom ≫ A') :
    characteristic A hM = characteristic A' (hM.ofIso α) := by
  obtain ⟨𝒰, he⟩ := exists_frame_cover hM
  apply polynomial_ext_of_openCover 𝒰
  intro i
  let f := 𝒰.f i
  let e := (he i).some
  rw [characteristic_frame hM A f e,
    characteristic_frame (hM.ofIso α) A' f (e ≪≫ (Scheme.Modules.pullback f).mapIso α)]
  apply congrArg (freeChar (𝒰.X i) n)
  simp only [inFrame_eq, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc]
  rw [← Functor.map_comp_assoc, ← h, ← Functor.map_comp_assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- 構成D.7・16.31 の階数零の因子。第6章の指定階数が零なら、
任意の自己射に対し各フレーム上で空行列の行列式を得る。 -/
theorem characteristic_empty (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M 0) :
    characteristic A hM = 1 := by
  obtain ⟨𝒰, he⟩ := exists_frame_cover hM
  apply polynomial_ext_of_openCover 𝒰
  intro i
  rw [characteristic_frame hM A _ (he i).some, Polynomial.map_one]
  exact freeChar_empty _ _

end SHIGURE.Diagnostic.Spectral
