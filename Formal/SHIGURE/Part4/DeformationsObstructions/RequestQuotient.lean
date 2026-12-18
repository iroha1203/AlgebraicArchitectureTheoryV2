import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRange

/-! # The induced injection on obstructions in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal

variable [Fintype Z] (h : Solves F t z)

/-- The projection to the internal cokernel, linear over the original
coordinate ring through the specified scalar point. -/
def columnClass :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    letI := Module.compHom (Coker F t z) (scalar F t z h).toRingHom
    (J → k) →ₗ[Ring F] Coker F t z := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (scalar F t z h).toAlgebra
  letI := Module.compHom (Coker F t z) (scalar F t z h).toRingHom
  exact { (LinearMap.range (internal F t z)).mkQ.toAddMonoidHom with
    map_smul' := fun a v => map_smul (LinearMap.range (internal F t z)).mkQ
      (scalar F t z h a) v }

/-- The equation-value injection descends to the obstruction quotients.
Only its additive structure is needed to compare the Ext groups. -/
def embed :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Obstruction (presentation F).toExtension k →+ Coker F t z := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (scalar F t z h).toAlgebra
  letI := Module.compHom (Coker F t z) (scalar F t z h).toRingHom
  refine ((LinearMap.range (dual (presentation F).toExtension k)).liftQ
    ((columnClass F t z h).comp (evaluate F)) ?_).toAddMonoidHom
  intro f hf
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((image F t z h f).mpr hf)

include h in
/-- The map on classes evaluates representatives on the original equations. -/
theorem embed_apply :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    ∀ f : Dual F, embed F t z h (Conormal.obstruction (presentation F).toExtension k f) =
      (LinearMap.range (internal F t z)).mkQ (evaluate F f) := by
  exact fun _ => rfl

include h in
/-- The induced map is injective even for redundant equations. -/
theorem embed_injective :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Function.Injective (embed F t z h) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (scalar F t z h).toAlgebra
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := obstruction_surjective k (presentation F).toExtension x
  rw [embed_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,image F t z h] at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

include h in
/-- Passing to the quotient cannot turn a proper inclusion of equation
values into a surjection, since every internal column already lifts. -/
theorem embed_surjective_iff :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    Function.Surjective (embed F t z h) ↔ Function.Surjective (evaluate F) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (scalar F t z h).toAlgebra
  constructor
  · intro s y
    obtain ⟨x,hx⟩ := s ((LinearMap.range (internal F t z)).mkQ y)
    obtain ⟨f,rfl⟩ := obstruction_surjective k (presentation F).toExtension x
    rw [embed_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨u,hu⟩ := hx
    refine ⟨f - dual (presentation F).toExtension k (frame (presentation F) k u), ?_⟩
    rw [map_sub,evaluated F t z h,hu,sub_sub_cancel]
  · intro s y
    obtain ⟨v,rfl⟩ := (LinearMap.range (internal F t z)).mkQ_surjective y
    obtain ⟨f,rfl⟩ := s v
    exact ⟨_,embed_apply F t z h f⟩

end SHIGURE.Request
