import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleExtend
import Formal.SHIGURE.Part4.HomologicalFoundations.TriangleTransport
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseDerived
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeDerived
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeDerived

/-!
# The transitivity triangle for cotangent complexes (Appendix C.1)

## Implementation notes

The short exact sequence lives on total complexes. Its connecting morphism
is the one from the mapping cone in the derived category. We use all three
comparisons to exhibit the actual vertices of C.1, including the derived
extension computed on the K-projective standard model at the left.
-/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory Pretriangulated DerivedCategory
universe u w
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The triangle of the short exact sequence on the original totals. -/
def totalTriangle : Triangle (DerivedCategory (ModuleCat.{u} A)) :=
  triangleOfSES (regrade_shortExact _ (totalSequence_shortExact f))

/-- The transitivity triangle for the composite k → B → A, in the order
derived base change, absolute cotangent complex, relative cotangent complex. -/
def transitivityTriangle : Triangle (DerivedCategory (ModuleCat.{u} A)) :=
  transport (totalTriangle f) (lowerDerivedIso f) (Bridge.absoluteDerivedIso f)
    (relativeDerivedIso f)

/-- The third standard comparison of C.1. All three arrows, including
the connecting morphism, come from the same short exact sequence. -/
theorem transitivity_distinguished :
    transitivityTriangle f ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) :=
  isomorphic_distinguished _
    (triangleOfSES_distinguished (regrade_shortExact _ (totalSequence_shortExact f))) _
    (transportIso (totalTriangle f) (lowerDerivedIso f) (Bridge.absoluteDerivedIso f)
      (relativeDerivedIso f)).symm

/-- Explicit vertices of the distinguished triangle and the projective
model justifying the computation of the derived tensor on the left. -/
theorem transitivity :
    (Cotangent.cochain B).IsKProjective ∧
    (transitivityTriangle f).obj₁ = Q.obj (derivedBaseChange f) ∧
    (transitivityTriangle f).obj₂ = Q.obj (Cotangent.cochain A) ∧
    (transitivityTriangle f).obj₃ = (Q (C := ModuleCat.{u} A)).obj (Cotangent.cochain (overBase f)) ∧
    transitivityTriangle f ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) :=
  ⟨Cotangent.cochain_isKProjective B, rfl, rfl, rfl, transitivity_distinguished f⟩

end SHIGURE.Transitivity
