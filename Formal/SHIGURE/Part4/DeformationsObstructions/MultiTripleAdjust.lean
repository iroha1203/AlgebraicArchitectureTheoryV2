import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTriplePoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLower

/-! # Corrections with a fixed lower point in Theorem 12.16(3) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {S : Generators k A ι}
variable [Fintype ι] {u v w : Tangent S}
namespace Corrections
variable (c : Corrections S u v w)

/-- A third-order term gives an actual point exactly when it cancels
the conormal residual for the chosen pair corrections. -/
theorem point_iff_adjusted (t : Ambient ι k) :
    (∃ g : A →ₐ[k] Triple k, ∀ i, g (S.val i) = c.inputs t i) ↔
      jacobian S t + c.residual = 0 := by
  rw [point_iff]
  have eqn (p : S.toExtension.ker) :
      aeval (c.inputs t) p.val =
        (tripleTop k).line (read S (jacobian S t + c.residual) p) := by
    rw [evaluate]
    change _ = (tripleTop k).line (read S (jacobian S t) p + read S c.residual p)
    rw [c.residual_apply,add_comm]
  constructor
  · intro h
    apply read_ext
    intro p
    apply (tripleTop k).faithful
    rw [← eqn,h]
    exact (map_zero (tripleTop k).line).symm
  · intro h p
    rw [eqn,h]
    exact map_zero (tripleTop k).line

/-- Lifts of the fixed point have exactly the adjusted coordinates,
with one free third-order scalar per variable before imposing the laws. -/
theorem lift_iff (g : A →ₐ[k] Triple k) :
    (tripleTop k).project.comp g = c.lower.point ↔
      ∃ t : Ambient ι k, ∀ i, g (S.val i) = c.inputs t i := by
  constructor
  · intro h
    have e (i : ι) : ∃ a : k, g (S.val i) =
        pack₃ (center S i) (u.val i) (v.val i) (w.val i) (c.x i) (c.y i) (c.z i) a := by
      have hx := (DFunLike.congr_fun h (S.val i)).trans (c.lower_apply i)
      rw [AlgHom.comp_apply,inputs_eq,tripleAt_apply] at hx
      obtain ⟨a,b,d,e,f,j,l,m,hd⟩ := triple_cases (g (S.val i))
      rw [hd,lower_triple] at hx
      rw [hd,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2.1,hx.2.2.2.2.2.2]
      exact ⟨m,rfl⟩
    exact ⟨fun i => (e i).choose,fun i => (e i).choose_spec⟩
  · rintro ⟨t,h⟩
    apply point_ext S
    intro i
    rw [AlgHom.comp_apply,h,lower_apply,inputs_eq,inputs_eq,tripleAt_apply,tripleAt_apply,lower_triple]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Corrections

end SHIGURE.Mixed
