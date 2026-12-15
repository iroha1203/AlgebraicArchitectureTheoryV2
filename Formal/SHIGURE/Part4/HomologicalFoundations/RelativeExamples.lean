import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeDerived

/-! # Loss of chains in the relative comparison of C.1 -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open Grid
/-- The positive horizontal degrees are killed by the comparison to
the full relative cotangent complex even though that map is a quasi-isomorphism. -/
theorem relativeComparison_not_injective [Nontrivial A] (n : ℕ) :
    ¬ Function.Injective ((relativeComparison f).f (n+1)) := by
  let e := relativeRepr f (n+1) 0
  let u : Prism.labels f 0 (n+1) →₀ A := Finsupp.single (0 : A) 1
  let x := e.symm u
  have hx : x ≠ 0 := by
    intro he
    have hu : u = 0 := (e.apply_symm_apply u).symm.trans ((congrArg e he).trans (map_zero e))
    exact one_ne_zero (Finsupp.single_eq_zero.mp hu)
  let y := (relativeGrid f).single (i := n+1) (j := 0) (Nat.add_zero (n+1)) x
  have hy : (relativeProjection f).f (n+1) y = 0 := by
    erw [relativeProjection_apply f (n+1) y]
    dsimp only [y]
    rw [single_other _ _ _ (Or.inl (by omega)), map_zero]
  intro hi
  have h : y = 0 := by
    apply hi
    simp only [relativeComparison, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      hy, map_zero]
  exact hx ((single_same (relativeGrid f) (Nat.add_zero (n+1)) x).symm.trans
    (congrArg (fun z : (relativeGrid f).diagonal (n+1) => z.val (n+1) 0) h))

end SHIGURE.Transitivity
