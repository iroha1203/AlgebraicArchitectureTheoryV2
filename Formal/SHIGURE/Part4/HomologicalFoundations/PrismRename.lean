import Formal.SHIGURE.Part4.HomologicalFoundations.PrismBasic

/-!
# Polynomial maps in the horizontal contraction (C.1, third comparison)

## Implementation notes

Horizontal faces act by a ring homomorphism on coefficients and by a function
on labels. Using `eval₂Hom` adds contributions from monomials that become equal.
The extra degeneracy on coefficients only preserves zero, so we use
`Finsupp.mapRange` with fixed labels. The example below explains why the
coefficient contraction must be separated from the change of labels.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism

universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {X Y Z : Type u}

/-- Simultaneous change of coefficients and labels for the horizontal faces of C.1. -/
def poly (g : R →+* S) (f : X → Y) : MvPolynomial X R →+* MvPolynomial Y S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp g) (fun x => MvPolynomial.X (f x))

/-- On constants, `poly` acts by the given coefficient homomorphism. -/
theorem poly_C (g : R →+* S) (f : X → Y) (r : R) :
    poly g f (MvPolynomial.C r) = MvPolynomial.C (g r) :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- On generators, `poly` acts by the given label map. -/
theorem poly_X (g : R →+* S) (f : X → Y) (x : X) :
    poly g f (MvPolynomial.X x) = MvPolynomial.X (f x) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The composition law for `poly` also covers faces that identify labels. -/
theorem poly_comp (g₂ : S →+* T) (f₂ : Y → Z) (g₁ : R →+* S) (f₁ : X → Y)
    (p : MvPolynomial X R) :
    poly g₂ f₂ (poly g₁ f₁ p) = poly (g₂.comp g₁) (f₂ ∘ f₁) p := by
  have e : (poly g₂ f₂).comp (poly g₁ f₁) = poly (g₂.comp g₁) (f₂ ∘ f₁) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, poly_C]
    · intro x
      simp only [RingHom.comp_apply, poly_X, Function.comp_apply]
  exact RingHom.congr_fun e p

/-- The identity law for `poly` supplies the initial end of a lifted prism. -/
theorem poly_id (p : MvPolynomial X R) : poly (RingHom.id R) id p = p :=
  MvPolynomial.map_id p

/-- With labels fixed, `poly` acts separately on each coefficient. -/
theorem coeff_poly_id (g : R →+* S) (p : MvPolynomial X R) (m : X →₀ ℕ) :
    MvPolynomial.coeff m (poly g id p) = g (MvPolynomial.coeff m p) :=
  MvPolynomial.coeff_map g p m

/-- In the coefficient prism of C.1, preserving zero suffices for finite support. -/
def coeffMap (v : R → S) (h : v 0 = 0) (p : MvPolynomial X R) : MvPolynomial X S :=
  Finsupp.mapRange v h p

/-- Coefficient formula for `coeffMap`, including monomials outside the support. -/
theorem coeff_coeffMap (v : R → S) (h : v 0 = 0) (p : MvPolynomial X R) (m : X →₀ ℕ) :
    MvPolynomial.coeff m (coeffMap v h p) = v (MvPolynomial.coeff m p) :=
  MvPolynomial.coeff_mapRange v h p m

/-- Merging two labels before squaring coefficients gives linear coefficient four.
Squaring first gives two, ruling out unrestricted commutation in the prism of C.1. -/
theorem coeffMap_square_ne_poly :
    coeffMap (fun z : ℤ => z * z) (zero_mul 0)
        (poly (RingHom.id ℤ) (fun _ : Bool => ()) (MvPolynomial.X false + MvPolynomial.X true)) ≠
      poly (RingHom.id ℤ) (fun _ : Bool => ())
        (coeffMap (fun z : ℤ => z * z) (zero_mul 0) (MvPolynomial.X false + MvPolynomial.X true)) := by
  have fixed : coeffMap (fun z : ℤ => z * z) (zero_mul 0)
      (MvPolynomial.X false + MvPolynomial.X true) = MvPolynomial.X false + MvPolynomial.X true := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_coeffMap, MvPolynomial.coeff_add, MvPolynomial.coeff_X', MvPolynomial.coeff_X']
    by_cases hm : Finsupp.single false 1 = m
    · have ht : Finsupp.single true 1 ≠ m := by
        rw [← hm, ne_eq, Finsupp.single_left_inj one_ne_zero]
        decide
      rw [if_pos hm, if_neg ht]
      decide
    · rw [if_neg hm]
      split <;> decide
  rw [fixed, map_add, poly_X, poly_X]
  intro e
  have c := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) e
  rw [coeff_coeffMap, MvPolynomial.coeff_add, MvPolynomial.coeff_X] at c
  exact (by decide : (1 + 1 : ℤ) * (1 + 1) ≠ 1 + 1) c

end SHIGURE.Transitivity.Prism
