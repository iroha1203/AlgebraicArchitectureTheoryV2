import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictFiberEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomEquivalence

/-! # The actual strict endpoint fiber is the entire original Hom set

The strict fiber in Theorem 7.6 is taken inside every actual comparison
fixed model. Direct original-symbol readback and whole endpoint equality
transport identify it with all actual quotient FixedHoms. Neither direction
requires chosen endpoint isomorphisms or invertibility of the state map.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6: the whole actual strict endpoint fiber presents every original quotient FixedHom. -/
def strictEndpointHomEquiv (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) :
    StrictEndpointFiber f D A B ≃ FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B) :=
  (strictFiberLawfulEquiv f D A B).trans (fixedHomEquiv f D A B)

/-- Fiber/Hom API: all original arrow values are those of the directly read raw family with only endpoint-equality transport. -/
theorem strictEndpointHomEquiv_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (C : StrictEndpointFiber f D A B)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier D f B s)
      ((strictEndpointHomEquiv f D A B C).modelHom.hom.onSort s x) =
        completeMaps f D A B (strictFiberLawfulEquiv f D A B C).val s x :=
  fixedHomEquiv_apply f D A B (strictFiberLawfulEquiv f D A B C) s x

/-- Inverse API: every original FixedHom reconstructs the actual independent assembly of its entire raw family. -/
theorem strictEndpointHomEquiv_symm_val (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    ((strictEndpointHomEquiv f D A B).symm g).val =
      assembleComparisonFixedModel f D A B (fromFixedHomMaps f D A B g)
        (fromFixedHom_preserves f D A B g) :=
  strictFiberLawfulEquiv_symm_val f D A B ((fixedHomEquiv f D A B).symm g)

/-- Original-assembly normalization: the fiber equivalence gives exactly the original raw-map FixedHom constructor. -/
theorem strictEndpointHomEquiv_assemble (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    strictEndpointHomEquiv f D A B (StrictEndpointFiber.assemble f D A B H) = fixedHomEquiv f D A B H := by
  change fixedHomEquiv f D A B
    (strictFiberLawfulEquiv f D A B (StrictEndpointFiber.assemble f D A B H)) = _
  rw [strictFiberLawfulEquiv_assemble]

/-- Every actual strict-fiber object is recovered as a whole object after Hom readback and reconstruction. -/
theorem strictEndpointHomEquiv_left_inverse (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (C : StrictEndpointFiber f D A B) :
    (strictEndpointHomEquiv f D A B).symm (strictEndpointHomEquiv f D A B C) = C :=
  (strictEndpointHomEquiv f D A B).symm_apply_apply C

/-- Every original actual FixedHom is recovered in its entirety after reconstructing and reading its strict-fiber object. -/
theorem strictEndpointHomEquiv_right_inverse (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    strictEndpointHomEquiv f D A B ((strictEndpointHomEquiv f D A B).symm g) = g :=
  (strictEndpointHomEquiv f D A B).apply_symm_apply g

end SHIGURE.SemanticChanges.LiteralMixed
