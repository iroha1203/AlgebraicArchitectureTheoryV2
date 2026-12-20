import Formal.SHIGURE.Part5.Geometry.CopyBetti
import Formal.SHIGURE.Part5.Geometry.LineIndicator

/-!
# 定理D.3　生成元付き実現スキーム上の指定した次元関数

## Implementation notes

原始式から全コピーの読み出しを同時に作り、構成16.8 を一度適用する。
各コピーの複体の外部直和を選ぶと単一の原始入力を得たことが分からない。
第6章のスキーム同型と茎の比較を使い、実現スキーム上の点でも次元を計算する。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies.Marked
noncomputable section
namespace SHIGURE.Diagnostic.Copies
open scoped SHIGURE.Diagnostic.Line

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {m q : ℕ}
  (P : Algebra.Presentation k A (Fin m) (Fin q)) {n : ℕ} (a : Fin n → A)
  (β : PrimeSpectrum A → ℕ) (Λ : Type) [Field Λ] {Ω : Type} [Field Ω] [IsAlgClosed Ω]

/-- 定理D.3 の原始表示と読み出しから構成16.8 で作る診断層複体。 -/
abbrev realization :=
  Line.onRealizations P (readings (coefficients a β)) Λ
    (support (pieces a β)) (mono _ (pieces_mono a β))

/-- 定理D.3 の生成元付き実現スキームの幾何点での診断層複体の茎。 -/
abbrev realizationFiber
    (y : Spec (.of Ω) ⟶ markedScheme (Line.presentation P.relation) (Line.rank m) (Line.rank m)) :=
  ((SmallEtale.point y).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (realization P a β Λ)

/-- 定理D.3 のスキーム同型で対応する幾何点の茎を、コピーの直和の茎に同定する。 -/
def realizationFiberIso (x : Spec (.of Ω) ⟶ Spec (.of A)) :
    realizationFiber P a β Λ (x ≫ (Line.schemeIso P).inv.left) ≅ sumFiber a β Λ x :=
  Line.onRealizationsIso P (readings (coefficients a β)) Λ
    (support (pieces a β)) (mono _ (pieces_mono a β)) x ≪≫
      (RootFamily.scalarFiberIso (readings (coefficients a β)) Λ
        (support (pieces a β)) (mono _ (pieces_mono a β)) x).symm

/-- 定理D.3 の有限表示を指定した形。零・非零分割上の定値性から全幾何点で
指定した一次次元を得る。 -/
theorem finrank_realizationFiber (x : Spec (.of Ω) ⟶ Spec (.of A))
    (hb : ∀ x y : PrimeSpectrum A, (∀ i, a i ∈ x.asIdeal ↔ a i ∈ y.asIdeal) → β x = β y) :
    Module.finrank Λ
      ((realizationFiber P a β Λ (x ≫ (Line.schemeIso P).inv.left)).homology 1) =
      β (x (⊥ : PrimeSpectrum Ω)) :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso
    (realizationFiberIso P a β Λ x)).toLinearEquiv.finrank_eq.trans (finrank_sumFiber a β Λ x hb)

/-- 定理D.3 の実現スキームの任意の幾何点で、対応する素イデアルでの関数値を得る。 -/
theorem finrank_realizationFiber_at
    (y : Spec (.of Ω) ⟶ markedScheme (Line.presentation P.relation) (Line.rank m) (Line.rank m))
    (hb : ∀ x y : PrimeSpectrum A, (∀ i, a i ∈ x.asIdeal ↔ a i ∈ y.asIdeal) → β x = β y) :
    Module.finrank Λ ((realizationFiber P a β Λ y).homology 1) =
      β ((y ≫ (Line.schemeIso P).hom.left) (⊥ : PrimeSpectrum Ω)) := by
  let j := (Over.forget (Spec (.of k))).mapIso (Line.schemeIso P)
  have e : (y ≫ (Line.schemeIso P).hom.left) ≫ (Line.schemeIso P).inv.left = y := by
    rw [Category.assoc]
    exact (congrArg (fun f => y ≫ f) j.hom_inv_id).trans (Category.comp_id y)
  have eq := finrank_realizationFiber P a β Λ (y ≫ (Line.schemeIso P).hom.left) hb
  rw [e] at eq
  exact eq

end SHIGURE.Diagnostic.Copies
