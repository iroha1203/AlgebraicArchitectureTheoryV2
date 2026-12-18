import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRing

/-! # The common origin of Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]

/-- The original origin on the two axes. -/
def old : Plane k →ₐ[k] k := point ![0,0] (equations k) (on_axis k 0)

/-- Both coordinates vanish at the origin. -/
theorem old_zero (i : Fin 2) : old k (coordinate k i) = 0 := by
  have e : old k (coordinate k i) = (![0,0] : Fin 2 → k) i := MvPolynomial.aeval_X _ _
  rw [e]
  fin_cases i <;> rfl

/-- The new origin is sent to the old one. -/
theorem based : (Polynomial.aeval (0 : k)).comp (impose k) = old k := by
  apply ext
  intro i
  rw [AlgHom.comp_apply,old_zero]
  fin_cases i
  · exact (congrArg (Polynomial.aeval (0 : k)) (first k)).trans (Polynomial.aeval_X _)
  · exact (congrArg (Polynomial.aeval (0 : k)) (second k)).trans (map_zero _)

/-- The vertical direction of Theorem 12.4 as an actual lift. -/
def verticalPoint : Plane k →ₐ[k] RingAt k 2 :=
  (deformations k 0 ⟨![0,1], (vertical k).1⟩).val

/-- The new equation kills a nonzero coordinate of this lift. -/
theorem lost : ¬ ∃ g : k[X] →ₐ[k] RingAt k 2, g.comp (impose k) = verticalPoint k := by
  rintro ⟨g,h⟩
  have e := AlgHom.congr_fun h (coordinate k 1)
  rw [AlgHom.comp_apply,second,map_zero] at e
  have d : verticalPoint k (coordinate k 1) = jet (0 : k) 1 :=
    realize_X ![0,0] (equations k) (law k) (on_axis k 0) rfl
      ⟨![0,1],(vertical k).1⟩ 1
  exact one_ne_zero ((jet_zero _ _).mp (d.symm.trans e.symm)).2

end SHIGURE.AxisLaw
