import Formal.SHIGURE.Part6.RepairObservation.Charts.Correction
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Equations of the response subschemes

## Implementation notes

Take one indeterminate for each named response over the chosen chart.
The residuals for the representative and the correction give polynomials
in those indeterminates. We check evaluation at every ring-valued response,
so the equations also detect the nilpotent directions of the base.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix MvPolynomial

/-- The linear residual defining the image of the matrix specializes
together with the right hand side. -/
theorem Pivot.map_residual {I : Type*} {N : Type*} {R : Type*} [CommRing R]
    {r : ℕ} (p : Pivot I N r) (A : Matrix I N R) [Fintype N] [DecidableEq N]
    (hp : p.Valid A) (b : I → R) {S : Type*} [CommRing S] (ψ : R →+* S) :
    ψ ∘ p.residual A b = p.residual (A.map ψ) (ψ ∘ b) := by
  funext i
  change ψ (b i - (A *ᵥ p.solve A b) i) =
    ψ (b i) - (A.map ψ *ᵥ p.solve (A.map ψ) (ψ ∘ b)) i
  rw [map_sub, ψ.map_mulVec, p.map_solve A hp b ψ]

namespace Equations.Pivots

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {E : Equations R I N P H J} {t : PrimeSpectrum R}
  [Fintype N] [Fintype H] (p : E.Pivots t) (φ : R →+* S) [DecidableEq N]

/-- Equations for the response y to come from an input with known value s. -/
def inputTest (y : J → S) : I ⊕ J → S :=
  p.observation.residual (E.map φ).Q (Sum.elim (E.map φ).s y)

/-- Equations for the representative input to be correctable. -/
def repairTest [DecidableEq H] (y : J → S) : P → S :=
  p.correctionBlock.residual (E.map φ).D (p.rhs φ y)

/-- The polynomial equations for the consistency subscheme of responses. -/
def inputPolys : I ⊕ J → MvPolynomial J S :=
  p.inputTest ((C : S →+* MvPolynomial J S).comp φ) X

/-- The additional polynomial equations of the correctable response locus. -/
def repairPolys [DecidableEq H] : P → MvPolynomial J S :=
  p.repairTest ((C : S →+* MvPolynomial J S).comp φ) X

variable {T : Type*} [CommRing T]

/-- The input test commutes with any map of coefficient rings. -/
theorem map_inputTest (h : Realizes p.conditions t φ) (ψ : S →+* T) (y : J → S) :
    ψ ∘ p.inputTest φ y = p.inputTest (ψ.comp φ) (ψ ∘ y) := by
  have e : ψ ∘ Sum.elim (E.map φ).s y = Sum.elim (E.map (ψ.comp φ)).s (ψ ∘ y) := by
    funext i
    cases i <;> rfl
  rw [inputTest, Pivot.map_residual _ _ (p.observation_chart φ h), e, map_Q, map_map]
  rfl

/-- Evaluating the polynomial consistency equations gives exactly the
input test at the given response over T. -/
theorem eval_inputPolys (h : Realizes p.conditions t φ) (ψ : S →+* T) (y : J → T) :
    eval₂Hom ψ y ∘ p.inputPolys φ = p.inputTest (ψ.comp φ) y := by
  have hc : (eval₂Hom ψ y).comp ((C : S →+* MvPolynomial J S).comp φ) = ψ.comp φ :=
    RingHom.ext fun x => eval₂Hom_C ψ y (φ x)
  have hx : eval₂Hom ψ y ∘ (X : J → MvPolynomial J S) = y :=
    funext (eval₂Hom_X' ψ y)
  rw [inputPolys, p.map_inputTest _ (h.map C), hc, hx]

variable [DecidableEq H]

/-- The correction residual commutes with arbitrary further specialization. -/
theorem map_repairTest (h : Realizes p.conditions t φ) (ψ : S →+* T) (y : J → S) :
    ψ ∘ p.repairTest φ y = p.repairTest (ψ.comp φ) (ψ ∘ y) := by
  rw [repairTest, Pivot.map_residual _ _ (p.differential_chart φ h), p.map_rhs φ h y ψ]
  rfl

/-- The second polynomial system evaluates to the correction residual
of the regular representative v_y. -/
theorem eval_repairPolys (h : Realizes p.conditions t φ) (ψ : S →+* T) (y : J → T) :
    eval₂Hom ψ y ∘ p.repairPolys φ = p.repairTest (ψ.comp φ) y := by
  have hc : (eval₂Hom ψ y).comp ((C : S →+* MvPolynomial J S).comp φ) = ψ.comp φ :=
    RingHom.ext fun x => eval₂Hom_C ψ y (φ x)
  have hx : eval₂Hom ψ y ∘ (X : J → MvPolynomial J S) = y :=
    funext (eval₂Hom_X' ψ y)
  rw [repairPolys, p.map_repairTest _ (h.map C), hc, hx]

end Equations.Pivots

end SHIGURE.RepairCharts
