import Formal.SHIGURE.Part5.Spectral.SpectrumValues

/-!
# 構成D.7・16.31　固有値の関数複体としての茎

## Implementation notes

補題D.6 の評価を支持の包含と可換な形で用い、関数の添字だけを固有値に移す。
成分ごとの同型が微分を保つことを明示するため、支持に関する自然同型から
セル複体の同型を得て、全次数の射影で評価を計算する。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.SmallEtale SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
    {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {B T : Scheme.{u}}
    {b : B ⟶ Spec (CommRingCat.of k)} {L S : Type u} [Finite S]
    {r : L → S → sig.SortType} (t : ∀ l s, Unary k sig (r l s) (r l s))
    (E : SchemeRealization P rank b)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B)
    (Λ : Type u) [Ring Λ]
open scoped RootFamily

/-- 定理D.8 の支持ごとの比較。幾何点での茎から固有値の関数加群へ移る。 -/
def eigenStalkIso (l : L) :
    RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ l ⋙
      (point x).sheafFiber ≅ eigenvalueSystem t E x Λ l :=
  RootFamily.stalkSystemIso B.toSpecΓ _ (polynomial_dvd t E) (Scalar.toChartMap x) Λ
    (polynomial_monic t E) x (spec_toChartMap x) l ≪≫ valueSystemIso t E x Λ l

/-- 定理D.8 の固有値の座標。補題D.6 の同じ根で評価する。 -/
theorem eigenStalkIso_apply (l : L) (V : Set S)
    (s : stalk x (direct (projection t E l V) Λ).val) (μ : eigenvalues t E x l V) :
    (eigenStalkIso t E x Λ l).hom.app (op V) s μ =
      ULift.up (rootStalk (RootFamily.square B.toSpecΓ (polynomial t E l V)) x
        (spec_toChartMap x) (polynomial_monic t E l V) Λ s
          (Set.inclusion (values_polynomial t E x l V).symm.subset μ)) := rfl

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理D.8・16.32 の小 étale 層複体の茎。微分は固有値集合への制限の交代和。 -/
def stalkIso :
    ((point x).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex t E Λ U h) ≅ CellSheaf.complex (eigenvalueSystem t E x Λ) U h :=
  CellSheaf.complexIso _ _ (point x).sheafFiber (eigenStalkIso t E x Λ) U h

/-- 定理D.8 の頂点成分は射影の茎と固有値での評価の合成。 -/
theorem stalkIso_zero (a : K.V) (l : L) :
    (stalkIso t E x Λ U h).hom.f 0 ≫ CellSheaf.proj (eigenvalueSystem t E x Λ) U.v a l =
      (point x).sheafFiber.map (CellSheaf.proj
        (RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ) U.v a l) ≫
        (eigenStalkIso t E x Λ l).hom.app (op (U.v a)) :=
  CellSheaf.complexIso_hom_f_zero_proj _ _ (point x).sheafFiber (eigenStalkIso t E x Λ) U h a l

/-- 定理D.8 の辺成分は射影の茎と固有値での評価の合成。 -/
theorem stalkIso_one (a : K.E) (l : L) :
    (stalkIso t E x Λ U h).hom.f 1 ≫ CellSheaf.proj (eigenvalueSystem t E x Λ) U.e a l =
      (point x).sheafFiber.map (CellSheaf.proj
        (RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ) U.e a l) ≫
        (eigenStalkIso t E x Λ l).hom.app (op (U.e a)) :=
  CellSheaf.complexIso_hom_f_one_proj _ _ (point x).sheafFiber (eigenStalkIso t E x Λ) U h a l

/-- 定理D.8 の面成分は射影の茎と固有値での評価の合成。 -/
theorem stalkIso_two (a : K.F) (l : L) :
    (stalkIso t E x Λ U h).hom.f 2 ≫ CellSheaf.proj (eigenvalueSystem t E x Λ) U.f a l =
      (point x).sheafFiber.map (CellSheaf.proj
        (RootFamily.system B.toSpecΓ (polynomial t E) (polynomial_dvd t E) Λ) U.f a l) ≫
        (eigenStalkIso t E x Λ l).hom.app (op (U.f a)) :=
  CellSheaf.complexIso_hom_f_two_proj _ _ (point x).sheafFiber (eigenStalkIso t E x Λ) U h a l

end SHIGURE.Diagnostic.Spectral
