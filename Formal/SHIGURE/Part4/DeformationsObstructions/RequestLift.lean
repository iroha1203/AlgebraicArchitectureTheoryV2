import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRead
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestProjection

/-! # Actual relative lifts in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- With the base algebra fixed by the demand, lifting a point of the
quotient is exactly choosing the unknown internal coefficients. -/
theorem lift_iff (h : Solves F t z) :
    letI := (aeval (R := k) t).toAlgebra
    letI := (demand t τ).toAlgebra
    (∃ f : Ring F →ₐ[MvPolynomial T k] RingAt k 2, (projection t τ).comp f = scalar F t z h) ↔
      Nonempty (Solutions F t z τ) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (demand t τ).toAlgebra
  constructor
  · rintro ⟨f,hf⟩
    have e (j : Z) : origin k 2 (by decide) (f (coordinate F j)) = z j :=
      (DFunLike.congr_fun hf (coordinate F j)).trans (scalar_apply F t z h j)
    choose u hu using fun j => exists_jet (e j)
    refine ⟨u,fun i => ?_⟩
    rw [← relative_eval, ← funext hu]
    exact read_zero F f i
  · rintro ⟨u,hu⟩
    have e (i : J) : aeval (fun j => jet (z j) (u j)) (relative F i) = 0 :=
      (relative_eval F t z τ u i).trans (hu i)
    refine ⟨descend F _ e,ext F ?_⟩
    intro j
    rw [AlgHom.comp_apply,descend_apply,scalar_apply,projection_apply,constant]

end SHIGURE.Request
