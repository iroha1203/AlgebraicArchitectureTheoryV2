import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingReduction
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingEquations

/-! # The kernel of reduction is the generated ideal -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable (m : ℕ) (U : I → Set (V ⊕ E)) (X : (Region U)ᵒᵖ)

/-- The period generates exactly the kernel, including on an empty region.
For the reverse inclusion the uniform quotient is computed by integer division. -/
theorem ideal_kernel :
    (equations m U).ideal X = RingHom.ker (reduce m X.unop.val) := by
  rw [period]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ rfl
    apply RingHom.mem_ker.mpr
    apply Subtype.ext
    funext v
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) m).mpr dvd_rfl
  · intro f hf
    have e := RingHom.mem_ker.mp hf
    apply Ideal.mem_span_singleton.mpr
    let g : scalars ℤ X.unop.val := ⟨fun i => f.val i / (m : ℤ),
      fun i j => congrArg (fun a : ℤ => a / (m : ℤ)) (f.property i j)⟩
    refine ⟨g,Subtype.ext (funext fun v => ?_)⟩
    have h : (f.val v : ZMod m) = 0 :=
      congrArg (fun z : scalars (ZMod m) X.unop.val => z.val v) e
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)).symm

end Graph
end SHIGURE.Rotation
