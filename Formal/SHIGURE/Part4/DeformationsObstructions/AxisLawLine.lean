import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawPoint

/-! # The tangent line of the new chart in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]

/-- The affine line's full deformation fiber over zero. -/
abbrev Line :=
  {g : k[X] →ₐ[k] RingAt k 2 // (origin k 2 (by decide)).comp g = Polynomial.aeval (0 : k)}

/-- Every scalar gives an actual infinitesimal deformation of the new point. -/
def along (u : k) : Line k :=
  ⟨Polynomial.aeval (jet (0 : k) u), by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X,Polynomial.aeval_X,constant]⟩

/-- Recover the value of the variable in the dual numbers. -/
theorem along_X (u : k) : (along k u).val Polynomial.X = jet 0 u := Polynomial.aeval_X _

/-- All lifts, with the unique scalar as coordinate. -/
def line : k ≃ Line k := Equiv.ofBijective (along k) (by
  constructor
  · intro u v e
    apply jet_injective (0 : k)
    rw [← along_X,← along_X,e]
  · intro g
    have h := AlgHom.congr_fun g.property Polynomial.X
    rw [AlgHom.comp_apply,Polynomial.aeval_X] at h
    obtain ⟨u,hu⟩ := exists_jet h
    exact ⟨u,Subtype.ext (Polynomial.algHom_ext ((along_X k u).trans hu.symm))⟩)

/-- Composition with the displayed ring map gives the comparison of fibers. -/
def compare (g : Line k) : Deformations ![0,0] (equations k) (on_axis k 0) :=
  ⟨g.val.comp (impose k), by
    rw [← AlgHom.comp_assoc,g.property]
    exact based k⟩

end SHIGURE.AxisLaw
