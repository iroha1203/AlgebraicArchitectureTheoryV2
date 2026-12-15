import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleMain

/-!
# The arrows of the cotangent transitivity triangle (Appendix C.1)

## Implementation notes

The three projections of `transitivityTriangle` give maps between the
specific derived objects of C.1. Taking all projections from this triangle
keeps the sign of the connecting map fixed by the same short exact sequence.
An independent cone construction would require a comparison of these maps.
-/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory Pretriangulated DerivedCategory
universe u w
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The first arrow of C.1 uses derived extension along `f`, computed
on the K-projective model of the cotangent complex of B over k. -/
def baseChangeToAbsolute :
    (Q (C := ModuleCat.{u} A)).obj (derivedBaseChange f) ⟶
      (Q (C := ModuleCat.{u} A)).obj (Cotangent.cochain A) :=
  (transitivityTriangle f).mor₁

/-- The second arrow of C.1 passes from differentials over k to
differentials over B, with the B-algebra structure on A given by `f`. -/
def absoluteToRelative :
    (Q (C := ModuleCat.{u} A)).obj (Cotangent.cochain A) ⟶
      (Q (C := ModuleCat.{u} A)).obj (Cotangent.cochain (overBase f)) :=
  (transitivityTriangle f).mor₂

/-- The connecting map of C.1 lands in the cohomological shift of
the derived extension of the cotangent complex of B over k. -/
def relativeConnecting :
    (Q (C := ModuleCat.{u} A)).obj (Cotangent.cochain (overBase f)) ⟶
      ((Q (C := ModuleCat.{u} A)).obj (derivedBaseChange f))⟦(1 : ℤ)⟧ :=
  (transitivityTriangle f).mor₃

/-- The three named arrows of C.1 form a distinguished triangle for
every composite k → B → A, including nonflat extensions. -/
theorem transitivity_mk_distinguished :
    Triangle.mk (baseChangeToAbsolute f) (absoluteToRelative f) (relativeConnecting f) ∈
      distTriang (DerivedCategory (ModuleCat.{u} A)) :=
  transitivity_distinguished f

/-- In C.1 the relative map kills the contribution from B after derived base change. -/
theorem baseChangeToAbsolute_comp_absoluteToRelative :
    baseChangeToAbsolute f ≫ absoluteToRelative f = 0 :=
  comp_distTriang_mor_zero₁₂ _ (transitivity_mk_distinguished f)

/-- In C.1 the connecting map kills the image of the absolute cotangent complex. -/
theorem absoluteToRelative_comp_relativeConnecting :
    absoluteToRelative f ≫ relativeConnecting f = 0 :=
  comp_distTriang_mor_zero₂₃ _ (transitivity_mk_distinguished f)

/-- Rotating the triangle of C.1 makes the shifted first map follow the connecting map. -/
theorem relativeConnecting_comp_baseChangeToAbsolute_shift :
    relativeConnecting f ≫ (baseChangeToAbsolute f)⟦(1 : ℤ)⟧' = 0 :=
  comp_distTriang_mor_zero₃₁ _ (transitivity_mk_distinguished f)

end SHIGURE.Transitivity
