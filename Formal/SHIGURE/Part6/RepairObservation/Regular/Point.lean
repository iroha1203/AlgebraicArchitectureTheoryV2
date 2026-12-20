import Formal.SHIGURE.Part6.RepairObservation.Regular.Generation
import Formal.SHIGURE.Part6.RepairObservation.Network.Generation

/-! # Actual input fibers of Setting 21.11

## Implementation notes

The affine system only requires the fixed and pasting conditions at the
input being tested. If an input exists, the directions are precisely the
input kernel of Construction 21.1 intersected with the known kernel.
The fixed and three-cell tests are interpreted in the native affine tower
for an arbitrary original operation on each edge.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R k I N A J : Type*} [CommRing R] [Field k]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  [Fintype (Edge V)] [DecidableEq (Edge V)]
  (D : Data R I N A J K) (B : Layout K) (S : Set B.Candidate)

/-- Linear directions of a known fiber obey exactly the known homogeneous
equations and the primitive input conditions of Construction 21.1. -/
theorem directions_iff (v : N → R) :
    (D.equations B S).L *ᵥ v = 0 ↔
      D.known *ᵥ v = 0 ∧ v ∈ D.network.input B.P := by
  change LinearMap.toMatrix' (D.conditions B) *ᵥ v = 0 ↔ _
  rw [LinearMap.toMatrix'_mulVec, D.network.mem_input]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),
      fun f hf => funext fun a => congrFun h (.inr (.inl (⟨f,hf⟩,a))),
      funext fun g => funext fun a => congrFun h (.inr (.inr (g,a)))⟩
  · rintro ⟨hi,hf,hg⟩
    funext row
    rcases row with i | (⟨f,a⟩ | ⟨g,a⟩)
    · exact congrFun hi i
    · exact congrFun (hf _ f.property) a
    · exact congrFun (congrFun hg g) a

/-- Recenter at *any* known input. The homogeneous coordinates then
describe the entire actual fiber, with no further restrictions. -/
theorem add_valid_iff (v w : N → R) (hv : D.Valid B v) :
    D.Valid B (v + w) ↔ D.known *ᵥ w = 0 ∧ w ∈ D.network.input B.P := by
  rw [← D.input_iff B ∅] at hv ⊢
  rw [mulVec_add, hv, add_eq_left, D.directions_iff]

/-- The generated equations characterize the actual reference frames with
the fixed laws, coherent comparisons and known data over a field. -/
theorem actual_iff (E : Data k I N A J K)
    (L : Edge V → (A → k) ≃ᵃ[k] (A → k)) (h : E.Aligned) (v : N → k) :
    (E.equations B S).L *ᵥ v = (E.equations B S).s ↔
      E.known *ᵥ v = E.value ∧ B.P.Fixed (E.network.actual L h v) ∧
        (E.network.actual L h v).Coherent := by
  rw [E.input_iff, E.network.actual_fixed_iff, E.network.actual_coherent_iff]
  rfl

/-- At every point, solving the regular input system gives all and only
the actual inputs of (21.1) with the prescribed known information. -/
theorem point_iff (t : PrimeSpectrum R)
    (L : Edge V → (A → t.asIdeal.ResidueField) ≃ᵃ[t.asIdeal.ResidueField]
      (A → t.asIdeal.ResidueField)) (h : D.Aligned) (v : N → t.asIdeal.ResidueField) :
    let φ := algebraMap R t.asIdeal.ResidueField
    let F := (D.change φ).network.actual L (D.aligned_map φ h) v
    ((D.equations B S).atPoint t).L *ᵥ v = ((D.equations B S).atPoint t).s ↔
      D.known.map φ *ᵥ v = φ ∘ D.value ∧ B.P.Fixed F ∧ F.Coherent := by
  dsimp only
  rw [← D.equations_atPoint]
  exact (D.change _).actual_iff B S L (D.aligned_map _ h) v

end SHIGURE.Ariadne.Regular.Data
