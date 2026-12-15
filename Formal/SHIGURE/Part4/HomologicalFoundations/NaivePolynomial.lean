import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveComplex

/-!
# Polynomial coordinates for (C.1)

Implementation notes. Use the presentation supplied by the original
surjection. The differential has finitely supported coordinates even
when the variable set is infinite.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory Algebra Algebra.Extension MvPolynomial
universe u
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- Construct (C.1) from a polynomial surjection on any small set of variables. -/
def polynomial (f : MvPolynomial ι k →ₐ[k] A) (hf : Function.Surjective f) :
    ChainComplex (ModuleCat.{u} A) ℕ :=
  complex (Generators.ofAlgHom f hf).toExtension

/-- The relation ideal of the chosen generators is exactly the input kernel. -/
theorem polynomial_kernel (f : MvPolynomial ι k →ₐ[k] A) (hf : Function.Surjective f) :
    (Generators.ofAlgHom f hf).toExtension.ker = RingHom.ker f :=
  Generators.ker_ofAlgHom f hf

variable (S : Generators k A ι)

/-- An element of the degree-one module of (C.1) has a relation representative. -/
theorem relation_surjective :
    Function.Surjective (Cotangent.mk (P := S.toExtension)) :=
  Cotangent.mk_surjective

/-- The ambiguity in that representative is precisely the square of the ideal. -/
theorem relation_eq_iff (x y : S.toExtension.ker) :
    Cotangent.mk (P := S.toExtension) x = Cotangent.mk y ↔
      x.val - y.val ∈ S.toExtension.ker ^ 2 :=
  Cotangent.mk_eq_mk_iff_sub_mem x y

/-- The basis of differentials gives free degree zero in (C.1). -/
def polynomialBasis : Module.Basis ι A ((complex S.toExtension).X 0) :=
  S.cotangentSpaceBasis

/-- At each variable the differential is the corresponding partial derivative
evaluated in A. The basis representation has finite support. -/
theorem polynomial_d_mk (x : S.toExtension.ker) (i : ι) :
    (polynomialBasis S).repr
      ((complex S.toExtension).d 1 0 (Cotangent.mk x)) i =
        aeval S.val (pderiv i x.val) := by
  rw [complex_d_mk]
  exact S.cotangentSpaceBasis_repr_one_tmul x.val i

/-- On the square of the relation ideal the base-changed differential is zero. -/
theorem polynomial_d_square (x : S.toExtension.ker) (hx : x.val ∈ S.toExtension.ker ^ 2) :
    TensorProduct.tmul S.Ring (1 : A) (KaehlerDifferential.D k S.Ring x.val) = 0 := by
  refine (complex_d_mk S.toExtension x).symm.trans ?_
  rw [(Cotangent.mk_eq_zero_iff _).mpr hx, map_zero]

end SHIGURE.Conormal
