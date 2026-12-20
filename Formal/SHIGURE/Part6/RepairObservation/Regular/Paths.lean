import Formal.SHIGURE.Part6.RepairObservation.Regular.Arrows

/-! # Path matrices and core equations in Setting 21.11

## Implementation notes

The recursive formula uses the last named edge on the left of the matrix
product. The core equations are transported as matrix identities. Thus
their validity after any coefficient change applies to *all* new states,
without requiring surjectivity of the ring homomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network Quiver
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {x y z : V} {R U I N A J : Type*} [CommRing R] [CommRing U]
  [Fintype A] [DecidableEq A] [Fintype N] (D : Data R I N A J K)

/-- Transport along a path in the given finite coordinates. -/
def core (p : Path x y) : Matrix A A R :=
  LinearMap.toMatrix' (linearPart D.network.M p).toLinearMap

/-- The empty path gives the identity matrix. -/
theorem core_nil (x : V) : D.core (Path.nil : Path x x) = 1 :=
  LinearMap.toMatrix'_id

/-- Append an edge by multiplying the matrices in composition order. -/
theorem core_cons (p : Path x y) (e : y ⟶ z) :
    D.core (p.cons e) = D.forward ⟨y,z,e⟩ * D.core p := by
  change LinearMap.toMatrix' ((Matrix.toLin' (D.forward ⟨y,z,e⟩)).comp
    (linearPart D.network.M p).toLinearMap) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  rfl

/-- Matrix evaluation is path transport on the state module. -/
theorem core_mulVec (p : Path x y) (a : A → R) :
    D.core p *ᵥ a = linearPart D.network.M p a :=
  LinearMap.toMatrix'_mulVec _ _

/-- The primitive core assumption can be tested face by face over the base. -/
theorem aligned_iff :
    D.Aligned ↔ ∀ f, D.core (K.left f) = D.core (K.right f) := by
  constructor
  · intro h f
    unfold core
    rw [h f]
  · intro h f
    ext a
    rw [← D.core_mulVec, ← D.core_mulVec, h f]

variable [DecidableEq N] (φ : R →+* U)

/-- Changing coefficients preserves transport in the forward direction. -/
theorem map_M (e : Edge V) (a : A → R) :
    φ.toAddMonoidHom.compLeft A (D.network.M e a) =
      (D.change φ).network.M e (φ.toAddMonoidHom.compLeft A a) :=
  compLeft_mulVec φ (D.forward e) a

/-- Changing coefficients preserves backward transport as well. -/
theorem map_inverse (e : Edge V) (a : A → R) :
    φ.toAddMonoidHom.compLeft A ((D.network.M e).symm a) =
      ((D.change φ).network.M e).symm (φ.toAddMonoidHom.compLeft A a) :=
  compLeft_mulVec φ (D.backward e) a

/-- Each path matrix specializes entry by entry. -/
theorem core_map (p : Path x y) : (D.change φ).core p = (D.core p).map φ :=
  matrix_map φ _ _ (map_linearPart D.network.M (D.change φ).network.M
    (φ.toAddMonoidHom.compLeft A) (D.map_M φ) p)

/-- Core equality holds on the base-changed network. -/
theorem aligned_map (h : D.Aligned) : (D.change φ).Aligned := by
  rw [aligned_iff] at h ⊢
  intro f
  rw [D.core_map, D.core_map, h f]

end SHIGURE.Ariadne.Regular.Data
