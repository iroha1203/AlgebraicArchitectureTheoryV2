import Formal.SHIGURE.Part4.DeformationsObstructions.MultiVariables

/-! # Recovering the polynomial quotient from its generators (Setting 12.15) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]
variable {k} {B : Type v} [CommRing B] [Algebra k B]

open MvPolynomial

/-- Two morphisms agree if they send all parameters to the same elements. -/
theorem parameters_ext {n : ℕ} (f g : Variables k n →ₐ[k] B)
    (h : ∀ i, f (parameter k i) = g (parameter k i)) : f = g := by
  let q := Ideal.Quotient.mkₐ k (powers k n)
  have e : f.comp q = g.comp q := MvPolynomial.algHom_ext h
  apply AlgHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun e p

/-- A tuple with the universal mapping property is the polynomial quotient. -/
def identify {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    (x : Fin n → A) (h : ∀ i, x i * x i = 0)
    (g : A →ₐ[k] Variables k n) (hg : ∀ i, g (x i) = parameter k i)
    (unique : ∀ u v : A →ₐ[k] A, (∀ i, u (x i) = v (x i)) → u = v) :
    Variables k n ≃ₐ[k] A := by
  let f := assign (k := k) x h
  have a : g.comp f = AlgHom.id k _ :=
    parameters_ext _ _ fun i => (congrArg g (assign_parameter x h i)).trans (hg i)
  have b : f.comp g = AlgHom.id k _ :=
    unique _ _ fun i => (congrArg f (hg i)).trans (assign_parameter x h i)
  exact AlgEquiv.ofAlgHom f g b a

end SHIGURE.Mixed
