import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomReadback

/-! # Recovery of every original fixed-model arrow's primitive equations

Construction 7.5 completes a variable family by the prescribed fixed identity.
For every actual arrow of Definition 2.2, this completion recovers every
original carrier component. Theorem 7.6 then obtains the primitive equations
from the original structure map through the existing Part I interpretation
API; a preservation certificate is an output, not additional input.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5 API: completion recovers all original components of any actual
FixedHom, using its Definition 2.2 identity condition on the fixed sorts. -/
theorem completeMaps_fromFixedHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B))
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    completeMaps f D A B (fromFixedHomMaps f D A B g) s x = fixedHomMaps f D A B g s x := by
  classical
  by_cases fixed : s ∈ Set.range P.names.val.onSort
  · obtain ⟨k, rfl⟩ := fixed
    rw [completeMaps_fixed, fixedHomMaps_apply, g.fixes k x]
    simp only [cast_cast]
  · exact completeMaps_variable f D A B (fromFixedHomMaps f D A B g) ⟨s, fixed⟩ x

/-- Theorem 7.6 recovery API: the entire completed representative-valued family
is the original model arrow transported to the canonical interpretation. -/
theorem completeH_fromFixedHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    completeH f D A B (fromFixedHomMaps f D A B g) =
      (representativeModelHom f D A B g).hom.onSort := by
  funext s x
  apply (Equiv.cast (congrArg B.model.obj.carrier (congrFun (representative_onSort f) s))).injective
  simp only [Equiv.cast_apply]
  rw [completeH_readout, representativeModelHom_apply, completeMaps_fromFixedHom]

/-- Theorem 7.6 inverse direction: every actual FixedHom supplies all the primitive
equations of Construction 7.5 via Definition 1.9's actual pullback interpretation. -/
theorem fromFixedHom_preserves (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    PrimitivePreserves (representative f) A.model B.model
      (completeH f D A B (fromFixedHomMaps f D A B g)) := by
  rw [completeH_fromFixedHom]
  exact (PrimitiveModelMap.ofModelHom (representativeModelHom f D A B g)).preserves

end SHIGURE.SemanticChanges.LiteralMixed
