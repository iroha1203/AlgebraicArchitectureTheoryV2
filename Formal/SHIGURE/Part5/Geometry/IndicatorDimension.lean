import Formal.SHIGURE.Part5.Geometry.IndicatorPeriods
import Formal.SHIGURE.Part5.Geometry.IndicatorFiber

/-!
# 補題D.2　任意の幾何点での指示条件と一次コホモロジー

## Implementation notes

補題D.2 の入力の有限表示は定理D.3 の原始表示を構成するときに必要になる。
ここでは任意の可換環の元から同じ読み出しと頂点交差を使う。
係数が体の場合には、指示条件を点の素イデアルで表した次元公式を併せて示す。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (g : Fin r → A) (h : A) (Λ : Type) (x : Spec (.of Ω) ⟶ Spec (.of A))

/-- 補題D.2 の各読み出しの値を定理16.9 のラベルの宇宙へ移す。 -/
abbrev valueAt (t : A) := ULift.up.{1} (atPoint x t)

section Ring
variable [CommRing Λ]

/-- 補題D.2 の茎の一次コホモロジーから、周期が残る全ラベルへの写像。 -/
def fiberPeriods :
    (fiber g h Λ x).homology 1 ≃ₗ[Λ] ({i // Active (read (valueAt x ∘ g) (valueAt x h)) i} → Λ) :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso (fiberIso g h Λ x)).toLinearEquiv.trans
    (periodEquiv (read (valueAt x ∘ g) (valueAt x h)) Λ)

/-- 補題D.2 の指示条件を満たすときの一周和による同型。 -/
def fiberEquiv
    (p : (∀ j, g j ∈ (x (⊥ : PrimeSpectrum Ω)).asIdeal) ∧ h ∉ (x (⊥ : PrimeSpectrum Ω)).asIdeal) :
    (fiber g h Λ x).homology 1 ≃ₗ[Λ] Λ :=
  let e := activeEquiv (valueAt x ∘ g) (valueAt x h)
    (((eval_iff_ker g h x).trans (ker_iff_point g h x)).mpr p)
  (fiberPeriods g h Λ x).trans
    ((LinearEquiv.funCongrLeft Λ Λ e).trans (LinearEquiv.funUnique Unit Λ Λ))

/-- 補題D.2 の指示条件を外れるすべての点で一次の類は消滅する。 -/
theorem subsingleton_fiber
    (p : ¬ ((∀ j, g j ∈ (x (⊥ : PrimeSpectrum Ω)).asIdeal) ∧ h ∉ (x (⊥ : PrimeSpectrum Ω)).asIdeal)) :
    Subsingleton ((fiber g h Λ x).homology 1) := by
  letI : IsEmpty {i // Active (read (valueAt x ∘ g) (valueAt x h)) i} := ⟨fun i =>
    p ((ker_iff_point g h x).mp ((eval_iff_ker g h x).mp
      ((exists_active_iff (valueAt x ∘ g) (valueAt x h)).mp ⟨i.val, i.property⟩)))⟩
  exact (fiberPeriods g h Λ x).injective.subsingleton

end Ring

open Classical in
/-- 補題D.2 から定理D.3 に渡す体係数での次元。幾何点と診断係数体は独立。 -/
theorem finrank_fiber [Field Λ] :
    Module.finrank Λ ((fiber g h Λ x).homology 1) =
      if (∀ j, g j ∈ (x (⊥ : PrimeSpectrum Ω)).asIdeal) ∧ h ∉ (x (⊥ : PrimeSpectrum Ω)).asIdeal
        then 1 else 0 := by
  split
  · rename_i p
    exact (fiberEquiv g h Λ x p).finrank_eq.trans (Module.finrank_self Λ)
  · rename_i p
    haveI := subsingleton_fiber g h Λ x p
    exact Module.finrank_zero_of_subsingleton

end SHIGURE.Diagnostic.Indicator
