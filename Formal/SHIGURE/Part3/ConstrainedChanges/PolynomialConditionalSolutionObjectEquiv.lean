import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Basis-preserving readout of the evaluated objects

## Implementation notes

Read the actual witness in the discrete groupoid from the value
of the given record. The pullback isomorphism is then unique.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory

/-- The object assertion following Corollary 8.9. Keeping the
basis gives a bijection, including the subset witness of (8.1). -/
def solutionObjectEquiv {C E : Type*} [Groupoid C] (e : C ⥤ Discrete E) (V : Set E) :
    {x : C // (e.obj x).as ∈ V} ≃ EvaluatedFiber e V where
  toFun x := ⟨x.val, ⟨⟨(e.obj x.val).as, x.property⟩⟩, Iso.refl _⟩
  invFun y := ⟨y.fst, by
    rw [Discrete.eq_of_hom y.iso.hom]
    exact y.snd.as.property⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨x, ⟨⟨z, hz⟩⟩, h⟩
    have eq : (e.obj x).as = z := Discrete.eq_of_hom h.hom
    subst z
    exact congrArg (fun i => (⟨x, ⟨⟨(e.obj x).as, hz⟩⟩, i⟩ : EvaluatedFiber e V))
      (Iso.ext (Subsingleton.elim _ _))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
