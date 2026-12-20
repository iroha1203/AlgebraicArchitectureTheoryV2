import Formal.SHIGURE.Part6.RepairObservation.Charts.Correction
import Formal.SHIGURE.Part6.RepairObservation.Regular.Point
import Formal.SHIGURE.Part6.RepairObservation.Regular.Restore

/-! # Applying the common regular correction in Proposition 21.13

## Implementation notes

The chart supplies a single residual test and a single vector for each
response. First apply the result over any ring satisfying the chart
equations, including the universal chart ring. Over a field the same
vector gives an actual repair in the original affine tower, for every
input with these replies. A failed test rules out every such repair.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network RepairCharts
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U k I N A J : Type*} [CommRing R] [CommRing U] [Field k]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)] (D : Data R I N A J K)
  (B : Layout K) (S : Set B.Candidate) [DecidablePred (· ∈ enabled B S)]
  [Fintype ↥(enabled B S)] [Fintype (Rows I A B)]
  [DecidableEq (Rows I A B)] [Fintype J] [DecidableEq J] {t : PrimeSpectrum R}

variable (p : (D.equations B S).Pivots t)
  (num : ∀ w, ((D.equations B S).atPoint t).L *ᵥ w = 0 →
    ((D.equations B S).atPoint t).O *ᵥ w = 0 →
    ((D.equations B S).atPoint t).B *ᵥ w = 0)

include num

omit [DecidablePred (· ∈ enabled B S)] in
/-- The vanishing residual computed from the responses alone says exactly
that the regular correction solves the generated system at the input. -/
theorem chart_equation_iff (φ : R →+* U) (hφ : Realizes p.conditions t φ)
    (y : J → U) (v : N → U) (hv : (D.change φ).Valid B v)
    (hy : (fun j => (D.change φ).network.read v ((D.change φ).probe j)) = y) :
    p.correctionBlock.residual ((D.equations B S).map φ).D (p.rhs φ y) = 0 ↔
      ((D.change φ).equations B S).D *ᵥ p.correction φ y =
        ((D.change φ).equations B S).b + ((D.change φ).equations B S).B *ᵥ v := by
  have hi := ((D.change φ).input_iff B S v).mpr hv
  have hr := ((D.change φ).replies B S v).trans hy
  rw [D.equations_map] at hi hr ⊢
  exact (p.residual_iff φ hφ num y v hi hr).trans (p.common_iff φ hφ num y v hi hr).symm

/-- On the chart itself the computed correction solves all the face laws
precisely on the prescribed zero locus. -/
theorem chart_laws_iff (φ : R →+* U) (hφ : Realizes p.conditions t φ)
    (aligned : D.Aligned) (y : J → U) (v : N → U) (hv : (D.change φ).Valid B v)
    (hy : (fun j => (D.change φ).network.read v ((D.change φ).probe j)) = y) :
    let M := (D.change φ).network
    let u := M.translations v + spread B S U A (p.correction φ y)
    p.correctionBlock.residual ((D.equations B S).map φ).D (p.rhs φ y) = 0 ↔
      ∀ f a, M.compare v f (evaluate M.M u (K.left f) a) = evaluate M.M u (K.right f) a :=
  (D.chart_equation_iff B S p num φ hφ y v hv hy).trans
    ((D.change φ).repaired_iff B S (D.aligned_map φ aligned) v _)

variable (φ : R →+* k) (hφ : Realizes p.conditions t φ)
  (aligned : D.Aligned) (L : Edge V → (A → k) ≃ᵃ[k] (A → k))
  (y : J → k) (v : N → k) (hv : (D.change φ).Valid B v)
  (hy : (fun j => (D.change φ).network.read v ((D.change φ).probe j)) = y)

include hφ hv hy

/-- A field-valued input admits an actual repair exactly when the common
residual vanishes. In particular a nonzero residual certifies impossibility. -/
theorem chart_repair_iff :
    p.correctionBlock.residual ((D.equations B S).map φ).D (p.rhs φ y) = 0 ↔
      Nonempty (Repair ((D.change φ).network.actual L (D.aligned_map φ aligned) v) B S) := by
  rw [(D.change φ).repair_iff B S L v (D.aligned_map φ aligned)]
  have hi := ((D.change φ).input_iff B S v).mpr hv
  have hr := ((D.change φ).replies B S v).trans hy
  rw [D.equations_map] at hi hr ⊢
  exact p.residual_iff φ hφ num y v hi hr

variable (ok : p.correctionBlock.residual ((D.equations B S).map φ).D (p.rhs φ y) = 0)

/-- Restore the actual lifts on every input of the successful response
fiber by applying the same correction to each input's own references. -/
def restore : Repair ((D.change φ).network.actual L (D.aligned_map φ aligned) v) B S :=
  (D.change φ).repairs B S L v (D.aligned_map φ aligned)
    ⟨p.correction φ y, (D.chart_equation_iff B S p num φ hφ y v hv hy).mp ok⟩

/-- The restored operation is the original primitive edge followed by
translation by the entry computed from the common responses. -/
theorem restore_apply (e : Edge V) (a : A → k) :
    (show (A → k) ≃ᵃ[k] (A → k) from
      (D.restore B S p num φ hφ aligned L y v hv hy ok).op e) a =
      spread B S k A (p.correction φ y) e + (D.change φ).network.edge v e a :=
  (D.change φ).restored_edge B S L v (D.aligned_map φ aligned)
    ⟨p.correction φ y, (D.chart_equation_iff B S p num φ hφ y v hv hy).mp ok⟩ e a

end SHIGURE.Ariadne.Regular.Data
