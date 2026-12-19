import Formal.SHIGURE.Part5.Geometry.CellDifferential
import Mathlib.Algebra.Homology.Additive

/-!
# 定理16.9　各支持での比較から診断複体の比較へ

## Implementation notes

構成16.8 の有限直和と微分に対し、茎と小 étale 層の逆像に共通の性質である
加法性を使う。各読み出しでの比較 `e` は補題D.1 の部分族への制限と整合する
同型に対応する。個々の支持での同型だけでは微分との可換性が従わないため、
支持の包含に関する自然同型を使う。有限直和の保存は加法性から得られる。
次数 0、1、2 以外では零対象の保存を用い、零対象の選択に依存する等式を避ける。
-/

open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section

universe u v w v' w'
namespace SHIGURE.Diagnostic.CellSheaf

variable {S L : Type u} [Finite L]
  {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type v'} [Category.{w'} D] [Preadditive D] [HasFiniteBiproducts D]
  (F : L → (Set S)ᵒᵖ ⥤ C) (G : L → (Set S)ᵒᵖ ⥤ D)
  (T : C ⥤ D) [T.Additive] (e : ∀ l, F l ⋙ T ≅ G l)
  {I : Type*} [Finite I] (a : I → Set S)

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
/-- 構成16.8 の添字型の宇宙によらず、加法関手は各次数の有限直和を保つ。
mathlib の `PreservesFiniteBiproducts` が扱う `Type 0` に有限性で移す。 -/
private theorem preserves_entries : PreservesBiproduct (entries F a) T where
  preserves {b} hb := by
    obtain ⟨n, ⟨p⟩⟩ := Finite.exists_equiv_fin (I × L)
    exact ⟨((T.mapBicone b).whiskerIsBilimitIff p.symm).toFun
      (isBilimitOfPreserves T ((b.whiskerIsBilimitIff p.symm).invFun hb))⟩

/-- 定理16.9 の各次数の比較。構成16.8 の有限個のセルと読み出しについて
補題D.1 に対応する各成分の比較を直和に移す。 -/
def termIso : T.obj (term F a) ≅ term G a :=
  letI := preserves_entries F T a
  T.mapBiproduct (entries F a) ≪≫
    biproduct.mapIso (g := entries G a) fun i => (e i.2).app (op (a i.1))

/-- 定理16.9 の `termIso` と構成16.8 の各読み出しへの射影の可換性。 -/
theorem termIso_hom_proj (i : I) (l : L) :
    (termIso F G T e a).hom ≫ proj G a i l =
      T.map (proj F a i l) ≫ (e l).hom.app (op (a i)) := by
  rw [termIso, Iso.trans_hom, Category.assoc, biproduct.mapIso_hom, proj,
    biproduct.map_π, ← Category.assoc, Functor.mapBiproduct_hom,
    biproduct.lift_π (f := T.obj ∘ entries F a)]
  rfl

/-- 定理16.9 の `termIso` と構成16.8 の制限の可換性。
補題D.1 に対応する自然性を支持の包含に適用する。 -/
theorem termIso_hom_read (i : I) (l : L) {V : Set S} (d : V ⊆ a i) :
    (termIso F G T e a).hom ≫ read G a i l d =
      T.map (read F a i l d) ≫ (e l).hom.app (op V) := by
  rw [read_eq, read_eq, ← Category.assoc, termIso_hom_proj, Category.assoc,
    ← (e l).hom.naturality, T.map_comp, Category.assoc]
  rfl

variable {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理16.9 の端点差との可換性。構成16.8 の面単調性により両端点の制限がある。 -/
theorem termIso_hom_d₀ :
    (termIso F G T e U.v).hom ≫ d₀ G U h = T.map (d₀ F U h) ≫ (termIso F G T e U.e).hom := by
  apply ext
  intro i l
  rw [Category.assoc, d₀_proj, Preadditive.comp_sub, termIso_hom_read, termIso_hom_read,
    Category.assoc, termIso_hom_proj, ← Category.assoc, ← T.map_comp, d₀_proj,
    T.map_sub, Preadditive.sub_comp]

/-- 定理16.9 の三辺の交代和との可換性。構成16.8 の制限に加法性を適用する。 -/
theorem termIso_hom_d₁ :
    (termIso F G T e U.e).hom ≫ d₁ G U h = T.map (d₁ F U h) ≫ (termIso F G T e U.f).hom := by
  apply ext
  intro i l
  rw [Category.assoc, d₁_proj, Preadditive.comp_add, Preadditive.comp_sub, termIso_hom_read,
    termIso_hom_read, termIso_hom_read, Category.assoc, termIso_hom_proj, ← Category.assoc,
    ← T.map_comp, d₁_proj, T.map_add, T.map_sub, Preadditive.add_comp, Preadditive.sub_comp]

/-- 定理16.9 の次数ごとの比較を定義16.1 の零延長に合わせる。 -/
private def degreeIso : ∀ n : ℤ, T.obj ((complex F U h).X n) ≅ (complex G U h).X n
  | 0 => termIso F G T e U.v
  | 1 => termIso F G T e U.e
  | 2 => termIso F G T e U.f
  | .ofNat (_n + 3) => T.mapZeroObject
  | .negSucc _n => T.mapZeroObject

/-- 定理16.9 の比較の隣接次数での可換性。定義16.1 の零延長により
端点差と三辺の交代和だけが残る。 -/
private theorem degreeIso_comm : ∀ n : ℤ,
    (degreeIso F G T e U h n).hom ≫ (complex G U h).d n (n + 1) =
      T.map ((complex F U h).d n (n + 1)) ≫ (degreeIso F G T e U h (n + 1)).hom
  | 0 => by
    rw [show (0 : ℤ) + 1 = 1 from rfl, Three.d_zero, Three.d_zero]
    exact termIso_hom_d₀ F G T e U h
  | 1 => by
    rw [show (1 : ℤ) + 1 = 2 from rfl, Three.d_one, Three.d_one]
    exact termIso_hom_d₁ F G T e U h
  | .ofNat (_n + 2) => (isZero_zero D).eq_of_tgt _ _
  | .negSucc _n => (T.map_isZero (isZero_zero C)).eq_of_src _ _

/-- 定理16.9 の複体の比較を与える補助構成。補題D.1 に対応する各読み出しの
自然同型から、構成16.8 の微分と可換な同型を得る。 -/
def complexIso :
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (complex F U h) ≅ complex G U h :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso F G T e U h) fun i j hij => by
    change i + 1 = j at hij
    subst j
    exact degreeIso_comm F G T e U h i

/-- 定理16.9 の `complexIso` の零次成分は頂点の支持での比較を与える。 -/
theorem complexIso_hom_f_zero_proj (i : K.V) (l : L) :
    (complexIso F G T e U h).hom.f 0 ≫ proj G U.v i l =
      T.map (proj F U.v i l) ≫ (e l).hom.app (op (U.v i)) :=
  termIso_hom_proj F G T e U.v i l

/-- 定理16.9 の `complexIso` の一次成分は辺の支持での比較を与える。 -/
theorem complexIso_hom_f_one_proj (i : K.E) (l : L) :
    (complexIso F G T e U h).hom.f 1 ≫ proj G U.e i l =
      T.map (proj F U.e i l) ≫ (e l).hom.app (op (U.e i)) :=
  termIso_hom_proj F G T e U.e i l

/-- 定理16.9 の `complexIso` の二次成分は面の支持での比較を与える。 -/
theorem complexIso_hom_f_two_proj (i : K.F) (l : L) :
    (complexIso F G T e U h).hom.f 2 ≫ proj G U.f i l =
      T.map (proj F U.f i l) ≫ (e l).hom.app (op (U.f i)) :=
  termIso_hom_proj F G T e U.f i l

end SHIGURE.Diagnostic.CellSheaf
