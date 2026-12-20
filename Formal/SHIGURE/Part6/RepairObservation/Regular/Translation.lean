import Formal.SHIGURE.Part6.RepairObservation.Regular.Paths

/-! # Generating path shifts and defects for (21.9)

## Implementation notes

The constant and linear parts follow the same ordered recursion. A path
may traverse an edge more than once. Specialization uses the compatibility
of the full path evaluation of Construction 21.1 with additive maps.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network Quiver
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {x y z : V} {R U I N A J : Type*} [CommRing R] [CommRing U]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  (D : Data R I N A J K)

/-- Linear coefficient of the path translation in (21.2). -/
def shift (p : Path x y) : Matrix A N R :=
  LinearMap.toMatrix' ((translation D.network.M p).comp D.network.T)

/-- The last edge acts on the preceding shift and contributes its own term. -/
theorem shift_cons (p : Path x y) (e : y ⟶ z) :
    D.shift (p.cons e) = D.forward ⟨y,z,e⟩ * D.shift p + D.T ⟨y,z,e⟩ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [add_mulVec, ← mulVec_mulVec, shift, shift,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply, LinearMap.comp_apply, translation_cons, D.forward_apply]
  change _ + (D.T ⟨y,z,e⟩ *ᵥ Pi.single i 1) = _
  rfl

/-- Evaluation of the generated coefficient recovers the actual affine shift. -/
theorem shift_apply (p : Path x y) (v : N → R) :
    translation D.network.M p (D.network.translations v) =
      translation D.network.M p D.t₀ + D.shift p *ᵥ v := by
  rw [shift, LinearMap.toMatrix'_mulVec, Primitives.translations, map_add]
  rfl

variable (φ : R →+* U)

/-- Intertwining of the edge input coefficients. -/
theorem map_T (v : N → R) :
    φ.toAddMonoidHom.compLeft A ∘ D.network.T v =
      (D.change φ).network.T (φ.toAddMonoidHom.compLeft N v) :=
  funext fun e => compLeft_mulVec φ (D.T e) v

/-- Intertwining of the comparison input coefficients. -/
theorem map_C (v : N → R) :
    φ.toAddMonoidHom.compLeft A ∘ D.network.C v =
      (D.change φ).network.C (φ.toAddMonoidHom.compLeft N v) :=
  funext fun f => compLeft_mulVec φ (D.C f) v

/-- The signed discrepancy at zero is determined over the base ring. -/
theorem map_delta_zero :
    φ.toAddMonoidHom.compLeft A ∘ D.network.delta 0 = (D.change φ).network.delta 0 := by
  rw [D.network.delta_zero, (D.change φ).network.delta_zero]
  exact map_signedDefect D.network.M K (D.change φ).network.M (φ.toAddMonoidHom.compLeft A)
    (D.map_M φ) D.t₀ D.c₀

/-- The signed input coefficient of the discrepancy specializes as well. -/
theorem map_defectMap (v : N → R) :
    φ.toAddMonoidHom.compLeft A ∘ D.network.defectMap v =
      (D.change φ).network.defectMap (φ.toAddMonoidHom.compLeft N v) := by
  have h := map_signedDefect D.network.M K (D.change φ).network.M (φ.toAddMonoidHom.compLeft A)
    (D.map_M φ) (D.network.T v) (D.network.C v)
  rw [D.map_T, D.map_C] at h
  exact h

/-- The discrepancy of an arbitrary input is preserved under specialization. -/
theorem map_delta (v : N → R) :
    φ.toAddMonoidHom.compLeft A ∘ D.network.delta v =
      (D.change φ).network.delta (φ.toAddMonoidHom.compLeft N v) := by
  rw [D.network.delta_affine, ← D.network.delta_zero, (D.change φ).network.delta_affine,
    ← (D.change φ).network.delta_zero]
  funext f
  exact (map_add (φ.toAddMonoidHom.compLeft A) _ _).trans
    (congrArg₂ (· + ·) (congrFun (D.map_delta_zero φ) f) (congrFun (D.map_defectMap φ v) f))

end SHIGURE.Ariadne.Regular.Data
