import Formal.SHIGURE.Part5.Geometry.PlaneRealization
import Formal.SHIGURE.Part5.Geometry.PlaneObstruction
import Formal.SHIGURE.Part5.Geometry.EtaleCover

/-!
# 定理16.27　幾何点での診断と導来ファイバーの不一致

## Implementation notes

任意のスキーム点を幾何点で覆うことで、全幾何点の次元の一致から
命題D.5 の全点の条件を導く。診断の係数は一定の体とし、導来ファイバーの
係数体は各点の剰余体を使う。
-/

open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
namespace SHIGURE.Diagnostic.Plane

variable (Λ : Type) [Field Λ] (E : CochainComplex (Spec (.of Coord)).Modules ℤ)

/-- 定理16.27 の二変数の非存在。どの擬連接複体にも、指定の実現上の
診断層複体と一次の次元が異なる幾何点がある。 -/
theorem exists_unequal (h : Betti.PseudoCoherent E) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (x : Spec (.of Ω) ⟶ Spec (.of Coord)),
      Module.finrank Λ
        ((Line.indicatorFiber presentation (fun _ : Fin 1 => X 0) (X 1) Λ x).homology 1) ≠
        Betti.betti h (x (⊥ : PrimeSpectrum Ω)) := by
  obtain ⟨p, hp⟩ := not_forall.mp (no_pseudoCoherent E h)
  obtain ⟨Ω, hΩ, hc, x, t, ht⟩ := SmallEtale.exists_geometricPoint _ p
  refine ⟨Ω, hΩ, hc, x, ?_⟩
  have eq : (⊥ : PrimeSpectrum Ω) = t := Subsingleton.elim _ _
  rw [finrank_indicator, eq, ht]
  exact Ne.symm hp

/-- 定理16.27 で完全複体に限定しても全幾何点の一致は不可能。 -/
theorem exists_unequal_perfect (h : Betti.Perfect E) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (x : Spec (.of Ω) ⟶ Spec (.of Coord)),
      Module.finrank Λ
        ((Line.indicatorFiber presentation (fun _ : Fin 1 => X 0) (X 1) Λ x).homology 1) ≠
        Betti.betti h.pseudoCoherent (x (⊥ : PrimeSpectrum Ω)) :=
  exists_unequal Λ E h.pseudoCoherent

end SHIGURE.Diagnostic.Plane
