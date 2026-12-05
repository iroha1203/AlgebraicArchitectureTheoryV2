import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedObjectEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictEndpointFiber
import Mathlib.Logic.Equiv.Basic

/-! # All actual strict endpoint fibers and their original lawful maps

Theorem 7.6 fixes both complete original endpoint models. Its strict fiber
inside all actual comparison models is equivalent to all original variable
map families satisfying the existing primitive preservation conditions.

## Implementation notes

Restrict the already established whole-model equivalence with mathlib's
`Equiv.subtypeEquiv`, then use `Equiv.sigmaSigmaSubtypeEq` to transport the
original map family along the two endpoint equalities. This retains every
actual model in the fiber and uses the standard dependent-sum fiber API;
no assembly-image definition or chosen endpoint isomorphisms are needed.
The later comparison with all actual quotient `FixedModel.Hom` arrows can
compose this equivalence with the lawful-map/arrow equivalence.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 API: restrict whole actual-model readback to both strict endpoint equalities. -/
def strictFiberDataEquiv (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) :
    StrictEndpointFiber f D A B ≃
      {X : ComparisonData f D // X.source = A ∧ X.target = B} :=
  (comparisonDataEquiv f D).subtypeEquiv (fun _ => Iff.rfl)

/-- Restricted readback API: its value is exactly the original actual-model data readout. -/
theorem strictFiberDataEquiv_apply_val (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (C : StrictEndpointFiber f D A B) :
    (strictFiberDataEquiv f D A B C).val = readData f D C.val := rfl

/-- Theorem 7.6: every actual model in the strict endpoint fiber corresponds to one whole lawful raw family. -/
def strictFiberLawfulEquiv (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) :
    StrictEndpointFiber f D A B ≃ LawfulVariableMaps f D A B :=
  (strictFiberDataEquiv f D A B).trans
    (Equiv.sigmaSigmaSubtypeEq (γ := LawfulVariableMaps f D) A B)

/-- Forward API: read the original entire raw family, transported only along the given endpoint equalities. -/
theorem strictFiberLawfulEquiv_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (C : StrictEndpointFiber f D A B) :
    strictFiberLawfulEquiv f D A B C =
      cast (congrArg₂ (LawfulVariableMaps f D) C.property.1 C.property.2)
        ⟨readVariableMaps f D C.val, readPreserves f D C.val⟩ := by
  exact Equiv.sigmaSigmaSubtypeEq_apply (strictFiberDataEquiv f D A B C)

/-- Inverse API: the complete underlying actual model uses exactly the originally supplied lawful family. -/
theorem strictFiberLawfulEquiv_symm_val (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    ((strictFiberLawfulEquiv f D A B).symm H).val =
      assembleComparisonFixedModel f D A B H.val H.property := by
  change (comparisonDataEquiv f D).symm
      ((Equiv.sigmaSigmaSubtypeEq (γ := LawfulVariableMaps f D) A B).symm H).val = _
  rw [Equiv.sigmaSigmaSubtypeEq_symm_apply]
  rfl

/-- Inverse normalization API: the equivalence inverse is the original strict-fiber assembly constructor. -/
theorem strictFiberLawfulEquiv_symm_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    (strictFiberLawfulEquiv f D A B).symm H = StrictEndpointFiber.assemble f D A B H :=
  Subtype.ext (strictFiberLawfulEquiv_symm_val f D A B H)

/-- Theorem 7.6 whole-model roundtrip: every original actual strict-fiber object is recovered. -/
theorem strictFiberLawfulEquiv_symm_apply_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (C : StrictEndpointFiber f D A B) :
    (strictFiberLawfulEquiv f D A B).symm (strictFiberLawfulEquiv f D A B C) = C :=
  (strictFiberLawfulEquiv f D A B).symm_apply_apply C

/-- Theorem 7.6 whole-family roundtrip: every originally supplied lawful family is recovered. -/
theorem strictFiberLawfulEquiv_apply_symm_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    strictFiberLawfulEquiv f D A B ((strictFiberLawfulEquiv f D A B).symm H) = H :=
  (strictFiberLawfulEquiv f D A B).apply_symm_apply H

/-- Constructor normalization API: original assembly followed by strict-fiber readback returns the entire input family. -/
theorem strictFiberLawfulEquiv_assemble (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    strictFiberLawfulEquiv f D A B (StrictEndpointFiber.assemble f D A B H) = H := by
  rw [← strictFiberLawfulEquiv_symm_apply f D A B H]
  exact strictFiberLawfulEquiv_apply_symm_apply f D A B H

/-- Whole actual-model normalization: assembling the direct strict-fiber readback recovers the original model. -/
theorem StrictEndpointFiber.assemble_readback_val (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (C : StrictEndpointFiber f D A B) :
    (StrictEndpointFiber.assemble f D A B (strictFiberLawfulEquiv f D A B C)).val = C.val := by
  rw [← strictFiberLawfulEquiv_symm_apply]
  exact congrArg Subtype.val (strictFiberLawfulEquiv_symm_apply_apply f D A B C)

end SHIGURE.SemanticChanges.LiteralMixed
