import Formal.SHIGURE.Part5.Geometry.LineDiagnostic
import Formal.SHIGURE.Part5.Geometry.IndicatorDimension

/-!
# 定理D.3　有限表示からの局所閉条件の実現

## Implementation notes

補題D.2 の各係数を、指定生成元を基底とする実現での原始式の係数として読む。
全支持と閉路辺に同じ手順を用いる。有限表示の代数が零環でも原始式の構成は
残り、幾何点での条件は空になる。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
namespace SHIGURE.Diagnostic.Line

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {m q : ℕ}
  (P : Algebra.Presentation k A (Fin m) (Fin q))

open Indicator

variable {r : ℕ} (g : Fin r → A) (h : A) (Λ : Type) [CommRing Λ]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))

/-- 補題D.2 の支持に定理D.3 の原始式を組み合わせた実現上の茎。 -/
abbrev indicatorFiber :=
  ((SmallEtale.point (x ≫ (schemeIso P).inv.left)).sheafFiber.mapHomologicalComplex
    (ComplexShape.up ℤ)).obj
      (onRealizations P (readings (read g h)) Λ (support r) (mono r))

/-- 補題D.2 の元の診断複体の茎との比較。構成16.8 の支持はすべて保存される。 -/
def indicatorFiberIso : indicatorFiber P g h Λ x ≅ Indicator.fiber g h Λ x :=
  onRealizationsIso P (readings (read g h)) Λ (support r) (mono r) x ≪≫
    (RootFamily.scalarFiberIso (readings (read g h)) Λ (support r) (mono r) x).symm

/-- 補題D.2 の肯定側。定理D.3 の生成元付き実現上で同じ一次診断を得る。 -/
def indicatorFiberEquiv
    (p : (∀ j, g j ∈ (x (⊥ : PrimeSpectrum Ω)).asIdeal) ∧ h ∉ (x (⊥ : PrimeSpectrum Ω)).asIdeal) :
    (indicatorFiber P g h Λ x).homology 1 ≃ₗ[Λ] Λ :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso
    (indicatorFiberIso P g h Λ x)).toLinearEquiv.trans (Indicator.fiberEquiv g h Λ x p)

/-- 補題D.2 の否定側。全辺の一致または全支持との不一致が破れると一次の類は消える。 -/
theorem subsingleton_indicatorFiber
    (p : ¬ ((∀ j, g j ∈ (x (⊥ : PrimeSpectrum Ω)).asIdeal) ∧ h ∉ (x (⊥ : PrimeSpectrum Ω)).asIdeal)) :
    Subsingleton ((indicatorFiber P g h Λ x).homology 1) :=
  let e := ((HomologicalComplex.homologyFunctor _ _ 1).mapIso
    (indicatorFiberIso P g h Λ x)).toLinearEquiv
  @Function.Injective.subsingleton _ _ _ e.injective (subsingleton_fiber g h Λ x p)

end SHIGURE.Diagnostic.Line
