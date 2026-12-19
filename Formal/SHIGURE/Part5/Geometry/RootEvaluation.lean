import Formal.SHIGURE.Part5.Geometry.RootPoints
import Formal.SHIGURE.Part5.Geometry.RootRestriction
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# 補題D.1・D.6　幾何ファイバーでの切断の評価と制限

## Implementation notes

`values P b` を保ったまま、係数変更した根代数のスペクトルへ移す。
この表示では、閉埋込みの作用を根の包含と直接比較できる。元のスペクトル上では
異なる幾何的な根が同じ点へ写り得るため、切断の同定には幾何ファイバーを使い、
元のスペクトルへの射影は別に計算する。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot

variable {A Ω : Type*} [CommRing A] [Field Ω] {P Q : A[X]} {b : A →+* Ω}

/-- 補題D.6 の根を元の係数環からの評価写像に渡す API。幾何点の係数写像を用いる。 -/
theorem value_eval₂_eq_zero (a : values P b) : P.eval₂ b a.val = 0 := by
  rw [← eval_map]
  exact a.property

variable [IsAlgClosed Ω]

/-- 補題D.1・D.6 の幾何ファイバーの点の同定。本文のモニック性を係数変更で移し、
幾何点の代数閉性を `pointsEquiv` に用いる。 -/
def fiberPointsEquiv (h : P.Monic) (b : A →+* Ω) :
    values P b ≃ PrimeSpectrum (AdjoinRoot (P.map b)) :=
  (Equiv.setCongr (show values P b = values (P.map b) (RingHom.id Ω) by
    rw [values_map, RingHom.id_comp])).trans (pointsEquiv (h.map b))

/-- 補題D.6 の `fiberPointsEquiv` の点を評価の核で表す API。
係数変更後は恒等写像で評価する。 -/
theorem fiberPointsEquiv_asIdeal (h : P.Monic) (a : values P b) :
    (fiberPointsEquiv h b a).asIdeal =
      RingHom.ker (AdjoinRoot.lift (RingHom.id Ω) a.val
        (show (P.map b).eval₂ (RingHom.id Ω) a.val = 0 by
          rw [eval₂_map, RingHom.id_comp, value_eval₂_eq_zero])) := rfl

/-- 補題D.1・D.6 の幾何ファイバーの点の射影。本文の係数変更で得た点を元の
根代数に引き戻すと、指定した根における係数写像 `b` 上の評価の核になる。 -/
theorem comap_map_fiberPointsEquiv_asIdeal (h : P.Monic) (a : values P b) :
    (PrimeSpectrum.comap (AdjoinRoot.map b P (P.map b) dvd_rfl)
      (fiberPointsEquiv h b a)).asIdeal =
        RingHom.ker (AdjoinRoot.lift b a.val (value_eval₂_eq_zero a)) := by
  rw [PrimeSpectrum.comap_asIdeal, fiberPointsEquiv_asIdeal, RingHom.comap_ker]
  congr 1
  apply AdjoinRoot.ringHom_ext
  · ext x
    simp
  · simp

/-- 補題D.6 のモニック多項式の整除による閉埋込みは、幾何ファイバー上で
同じ根を送る。根の包含は `values_mono` から得る。 -/
theorem comap_restrict_fiberPointsEquiv (hP : P.Monic) (hQ : Q.Monic) (d : Q ∣ P)
    (a : values Q b) :
    PrimeSpectrum.comap (restrict (Polynomial.map_dvd b d)) (fiberPointsEquiv hQ b a) =
      fiberPointsEquiv hP b (Set.inclusion (values_mono d b) a) := by
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal, fiberPointsEquiv_asIdeal, fiberPointsEquiv_asIdeal,
    RingHom.comap_ker]
  congr 1
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, restrict_comp_of, AdjoinRoot.lift_comp_of, AdjoinRoot.lift_comp_of]
  · rw [RingHom.comp_apply, restrict_root, AdjoinRoot.lift_root, AdjoinRoot.lift_root]

variable (Λ : Type*)

/-- 補題D.1・D.6 の幾何ファイバーの局所定数関数を根の上の関数と同定する。
本文のモニック性から離散性を得るため、値域は任意の集合でよい。 -/
def fiberSectionsEquiv (h : P.Monic) (b : A →+* Ω) :
    LocallyConstant (PrimeSpectrum (AdjoinRoot (P.map b))) Λ ≃ (values P b → Λ) where
  toFun f := f ∘ fiberPointsEquiv h b
  invFun f := ⟨f ∘ (fiberPointsEquiv h b).symm, by
    have := discreteTopology (h.map b)
    exact IsLocallyConstant.of_discrete _⟩
  left_inv f := LocallyConstant.ext fun x => congrArg f ((fiberPointsEquiv h b).apply_symm_apply x)
  right_inv f := funext fun a => congrArg f ((fiberPointsEquiv h b).symm_apply_apply a)

/-- 補題D.6 の `fiberSectionsEquiv` の評価式。各根に対応する点で切断を読む。 -/
theorem fiberSectionsEquiv_apply (h : P.Monic) (b : A →+* Ω)
    (f : LocallyConstant (PrimeSpectrum (AdjoinRoot (P.map b))) Λ) (a : values P b) :
    fiberSectionsEquiv Λ h b f a = f (fiberPointsEquiv h b a) := rfl

/-- 補題D.6 の幾何ファイバーへの切断の引き戻し。元の根スキームの局所定数関数を
根に対応する評価の核で読むと、引き戻しをその根で読んだ値を得る。 -/
theorem fiberSectionsEquiv_comap_map (h : P.Monic) (b : A →+* Ω)
    (f : LocallyConstant (PrimeSpectrum (AdjoinRoot P)) Λ) (a : values P b) :
    fiberSectionsEquiv Λ h b (LocallyConstant.comap
      ⟨PrimeSpectrum.comap (AdjoinRoot.map b P (P.map b) dvd_rfl),
        PrimeSpectrum.continuous_comap _⟩ f) a =
      f ⟨RingHom.ker (AdjoinRoot.lift b a.val (value_eval₂_eq_zero a)), RingHom.ker_isPrime _⟩ :=
  congrArg f (PrimeSpectrum.ext (comap_map_fiberPointsEquiv_asIdeal h a))

/-- 補題D.1・D.6 の閉埋込みに沿った幾何ファイバー上の切断の制限。
本文の整除による引き戻しは値集合の包含への前合成に対応する。 -/
theorem fiberSectionsEquiv_restrict (hP : P.Monic) (hQ : Q.Monic) (d : Q ∣ P)
    (b : A →+* Ω) (f : LocallyConstant (PrimeSpectrum (AdjoinRoot (P.map b))) Λ) :
    fiberSectionsEquiv Λ hQ b (LocallyConstant.comap
      ⟨PrimeSpectrum.comap (restrict (Polynomial.map_dvd b d)), PrimeSpectrum.continuous_comap _⟩ f) =
      fiberSectionsEquiv Λ hP b f ∘ Set.inclusion (values_mono d b) :=
  funext fun a => congrArg f (comap_restrict_fiberPointsEquiv hP hQ d a)

/-- 補題D.1・D.6 の診断係数環に対する幾何ファイバーでの関数加群の同型。
演算は点ごとに定まり、幾何点の体と係数環との関係を仮定しない。 -/
def fiberSectionsLinearEquiv [Ring Λ] (h : P.Monic) (b : A →+* Ω) :
    LocallyConstant (PrimeSpectrum (AdjoinRoot (P.map b))) Λ ≃ₗ[Λ] (values P b → Λ) where
  __ := fiberSectionsEquiv Λ h b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 補題D.6 の加群同型の評価 API。集合上の制限公式をそのまま使用できる。 -/
theorem fiberSectionsLinearEquiv_toEquiv [Ring Λ] (h : P.Monic) (b : A →+* Ω) :
    (fiberSectionsLinearEquiv Λ h b).toEquiv = fiberSectionsEquiv Λ h b := rfl

/-- 補題D.1・D.6 の診断係数に対する線形な制限。本文のモニック性と整除の下で、
切断の線形な引き戻しも同じ根の包含に沿う制限となる。 -/
theorem fiberSectionsLinearEquiv_restrict [Ring Λ] (hP : P.Monic) (hQ : Q.Monic)
    (d : Q ∣ P) (b : A →+* Ω) (f : LocallyConstant (PrimeSpectrum (AdjoinRoot (P.map b))) Λ) :
    fiberSectionsLinearEquiv Λ hQ b (LocallyConstant.comapₗ Λ
      ⟨PrimeSpectrum.comap (restrict (Polynomial.map_dvd b d)), PrimeSpectrum.continuous_comap _⟩ f) =
      fiberSectionsLinearEquiv Λ hP b f ∘ Set.inclusion (values_mono d b) :=
  fiberSectionsEquiv_restrict Λ hP hQ d b f

end SHIGURE.FiniteRoot
