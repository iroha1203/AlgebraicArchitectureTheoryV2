import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootProductChange
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# 定理16.9　読み出し変数のアフィン空間からの引き戻し

## Implementation notes

アフィン空間を多項式環のスペクトラムで表示すると、構成16.8 の各支持で根多項式を
同じ代入で比較できる。座標表示と `AffineSpace.homOfVector` の一致を示しておく。
`c` は第6章の実現族の構造射に対応し、診断係数環 `Λ` は固定する。
幾何点での一致だけでは層の射を指定できないため、補題D.1 の標準比較射を用いる。
-/

open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.SmallEtale SHIGURE.Diagnostic.RootFamily
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Scalar

variable {L S k A : Type u} [CommRing k] [CommRing A] (c : k →+* A) (a : L → S → A)

local notation "𝓟" => MvPolynomial (L × S) k
local notation "xₗₛ" => (fun (l : L) (s : S) => MvPolynomial.X (l, s) : L → S → 𝓟)
local notation "φ" => MvPolynomial.eval₂Hom c (Function.uncurry a)

/-- 定理16.9 のアフィン空間への射。構成16.8 の正則読み出しを座標環で代入する。 -/
abbrev readingMap : Spec (.of A) ⟶ Spec (.of 𝓟) := Spec.map (ofHom φ)

/-- 定理16.9 の `readingMap` をアフィン空間への射として同定する。
第6章の構造射と構成16.8 の各座標の大域切断を用いる。 -/
theorem readingMap_affineSpace :
    readingMap c a ≫ (AffineSpace.SpecIso (L × S) (.of k)).inv =
      AffineSpace.homOfVector (Spec.map (ofHom c))
        (fun p : L × S => (Scheme.ΓSpecIso (.of A)).inv (a p.1 p.2)) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over, AffineSpace.homOfVector_over,
      readingMap, ← Spec.map_comp, ← ofHom_comp, MvPolynomial.eval₂Hom_comp_C]
  · intro p
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, readingMap, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso (.of A)).inv
      (MvPolynomial.eval₂Hom_X' c (Function.uncurry a) p)

variable [Finite S]

/-- 定理16.9 の座標代入は構成16.8 の任意の有限支持で根多項式を保つ。
同じ値を取る Source も個別の因子として積に含める。 -/
theorem universal_product_map (l : L) (V : Set S) :
    (product (linear xₗₛ) l V).map φ = product (linear a) l V :=
  linear_map φ (fun i s => MvPolynomial.eval₂Hom_X' c (Function.uncurry a) (i, s)) l V

variable (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)
attribute [local instance] hasSheafifyModule

local notation "w" => Eq.trans (Category.id_comp (readingMap c a)) (Eq.symm (Category.comp_id _))

/-- 定理16.9 のアフィン空間からの引き戻し。構成16.8 の有限な添字と面に沿って
単調な支持を固定し、任意の読み出し `a` に対し小 étale 層の複体の同型を得る。
普遍根多項式のモニック性は一次因子から従う。 -/
def universalComplexIso :
    (((change (readingMap c a)).sheafPullback (ModuleCat.{u+1} Λ)
        (Spec (.of 𝓟)).smallEtaleTopology (Spec (.of A)).smallEtaleTopology).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
      (scalarComplex (𝟙 (Spec (CommRingCat.of 𝓟))) xₗₛ Λ U h) ≅
        scalarComplex (𝟙 (Spec (CommRingCat.of A))) a Λ U h :=
  changeComplexIso (product (linear xₗₛ)) (product (linear a))
    (product_dvd (linear xₗₛ)) (product_dvd (linear a)) φ (readingMap c a)
    w (universal_product_map c a) (product_monic (linear_monic xₗₛ)) Λ U h

local notation "Fₓ" => system (𝟙 (Spec (CommRingCat.of 𝓟))) (product (linear xₗₛ))
  (product_dvd (linear xₗₛ)) Λ
local notation "Fₐ" => system (𝟙 (Spec (CommRingCat.of A))) (product (linear a))
  (product_dvd (linear a)) Λ

/-- 定理16.9 の `universalComplexIso` の頂点成分。構成16.8 の頂点の支持に
座標代入を制限すると補題D.1 の標準比較射を得る。 -/
theorem universalComplexIso_zero (i : K.V) (l : L) :
    (universalComplexIso c a Λ U h).hom.f 0 ≫ CellSheaf.proj Fₐ U.v i l =
      ((change (readingMap c a)).sheafPullback (ModuleCat.{u+1} Λ)
        (Spec (.of 𝓟)).smallEtaleTopology (Spec (.of A)).smallEtaleTopology).map
          (CellSheaf.proj Fₓ U.v i l) ≫ SmallEtale.compare (transition_isPullback φ
        (readingMap c a) w (universal_product_map c a l (U.v i))) Λ :=
  changeComplexIso_zero (product (linear xₗₛ)) (product (linear a))
    (product_dvd (linear xₗₛ)) (product_dvd (linear a)) φ (readingMap c a)
    w (universal_product_map c a) (product_monic (linear_monic xₗₛ)) Λ U h i l

/-- 定理16.9 の `universalComplexIso` の辺成分。構成16.8 の辺の支持に
座標代入を制限すると補題D.1 の標準比較射を得る。 -/
theorem universalComplexIso_one (i : K.E) (l : L) :
    (universalComplexIso c a Λ U h).hom.f 1 ≫ CellSheaf.proj Fₐ U.e i l =
      ((change (readingMap c a)).sheafPullback (ModuleCat.{u+1} Λ)
        (Spec (.of 𝓟)).smallEtaleTopology (Spec (.of A)).smallEtaleTopology).map
          (CellSheaf.proj Fₓ U.e i l) ≫ SmallEtale.compare (transition_isPullback φ
        (readingMap c a) w (universal_product_map c a l (U.e i))) Λ :=
  changeComplexIso_one (product (linear xₗₛ)) (product (linear a))
    (product_dvd (linear xₗₛ)) (product_dvd (linear a)) φ (readingMap c a)
    w (universal_product_map c a) (product_monic (linear_monic xₗₛ)) Λ U h i l

/-- 定理16.9 の `universalComplexIso` の面成分。構成16.8 の面の支持に
座標代入を制限すると補題D.1 の標準比較射を得る。 -/
theorem universalComplexIso_two (i : K.F) (l : L) :
    (universalComplexIso c a Λ U h).hom.f 2 ≫ CellSheaf.proj Fₐ U.f i l =
      ((change (readingMap c a)).sheafPullback (ModuleCat.{u+1} Λ)
        (Spec (.of 𝓟)).smallEtaleTopology (Spec (.of A)).smallEtaleTopology).map
          (CellSheaf.proj Fₓ U.f i l) ≫ SmallEtale.compare (transition_isPullback φ
        (readingMap c a) w (universal_product_map c a l (U.f i))) Λ :=
  changeComplexIso_two (product (linear xₗₛ)) (product (linear a))
    (product_dvd (linear xₗₛ)) (product_dvd (linear a)) φ (readingMap c a)
    w (universal_product_map c a) (product_monic (linear_monic xₗₛ)) Λ U h i l

end SHIGURE.Diagnostic.Scalar
