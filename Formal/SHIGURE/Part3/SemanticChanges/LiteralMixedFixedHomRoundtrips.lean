import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomRecovery

/-! # Whole-arrow and raw-family roundtrips for the actual FixedHom set

Theorem 7.6 at independent strictly fixed endpoints recovers the entire Hom
set. Restricting a constructed arrow retains every original variable map;
reconstructing an arbitrary actual FixedHom returns that whole original
arrow, including its fixed components and its original quotient pullback.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 raw-family roundtrip: every primitive-preserving variable family
is recovered unchanged from its actual constructed fixed-model arrow. -/
theorem fromFixedHomMaps_toFixedHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : VariableMaps f D A B)
    (preserves : PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)) :
    fromFixedHomMaps f D A B (toFixedHom f D A B H preserves) = H := by
  funext s x
  exact toFixedHom_variable f D A B H preserves s x

/-- Theorem 7.6 whole-arrow roundtrip: all actual FixedHoms are recovered,
with preservation generated from the input arrow rather than supplied as a premise. -/
theorem toFixedHom_fromFixedHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    toFixedHom f D A B (fromFixedHomMaps f D A B g)
      (fromFixedHom_preserves f D A B g) = g := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  apply (Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D f B s)).injective
  simp only [Equiv.cast_apply]
  exact (toFixedHom_apply f D A B (fromFixedHomMaps f D A B g)
    (fromFixedHom_preserves f D A B g) s x).trans
      (completeMaps_fromFixedHom f D A B g s x)

end SHIGURE.SemanticChanges.LiteralMixed
