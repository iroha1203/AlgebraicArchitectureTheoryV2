import Formal.SHIGURE.Part5.Spectral.FramePoint
import Formal.SHIGURE.Part5.Geometry.RootValueSystem
import Formal.SHIGURE.Part5.Geometry.RootProductChange

/-!
# 補題D.6　任意の基底上のモニック多項式

## Implementation notes

補題D.6 の相対スペクトラムを、各大域係数を含む環上の根スキームと
標準射の引き戻しで表示する。幾何点の射から係数準同型を取り出し、
射影と整除に沿う制限をそのまま幾何点の計算に用いる。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

open CategoryTheory.Limits SHIGURE.FiniteRoot SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ B) {P Q : Polynomial Γ(B, ⊤)} (Λ : Type u) [Ring Λ]

/-- 補題D.6 の任意のスキーム上の根の層の茎。
係数は大域切断に幾何点の射を適用して得る。 -/
def globalStalk (hP : P.Monic) :
    stalk x (direct (RootFamily.display B.toSpecΓ P) Λ).val ≃ₗ[Λ]
      (values P (Scalar.toChartMap x) → Λ) :=
  rootStalk (RootFamily.square B.toSpecΓ P) x (spec_toChartMap x) hP Λ

/-- 補題D.6 の整除による制限は、同じ幾何点での根集合の包含に沿う関数の制限。 -/
theorem globalStalk_restrict (hP : P.Monic) (hQ : Q.Monic) (d : Q ∣ P)
    (s : stalk x (direct (RootFamily.display B.toSpecΓ P) Λ).val) :
    globalStalk x Λ hQ ((point x).presheafFiber.map
      (restriction _ _ Λ (RootFamily.embed B.toSpecΓ d) (RootFamily.embed_display _ _)).val s) =
      globalStalk x Λ hP s ∘ Set.inclusion (values_mono d (Scalar.toChartMap x)) :=
  RootFamily.rootStalk_restrict B.toSpecΓ _ Λ x (spec_toChartMap x) hP hQ d s

/-- 補題D.6 の次数零の多項式 1 は任意の基底上で空の根スキームを与える。 -/
theorem empty_scheme_one (X : Scheme.{u}) : IsEmpty (RootFamily.scheme X.toSpecΓ 1) := by
  letI := isEmpty_spec_one Γ(X, ⊤)
  exact Function.isEmpty (RootFamily.toModel X.toSpecΓ 1)

/-- 補題D.6 の次数零の場合の茎は零加群。 -/
theorem isZero_stalk_one :
    IsZero (stalk x (direct (RootFamily.display B.toSpecΓ 1) Λ).val) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun s t => (globalStalk x Λ Polynomial.monic_one).injective ?_⟩
  funext a
  exact (one_ne_zero (α := Ω) (by
    simpa only [mem_values, Polynomial.map_one, Polynomial.eval_one] using a.property)).elim

end SHIGURE.Diagnostic.Spectral
