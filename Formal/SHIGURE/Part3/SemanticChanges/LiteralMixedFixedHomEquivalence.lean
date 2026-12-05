import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomRoundtrips

/-! # Every actual FixedHom and every primitive-preserving raw map

Theorem 7.6 recovers the entire original Hom set for independent fixed
endpoints. The inverse reads the original arrow's carrier functions; it
does not choose a semantic arrow from an existence proof or restrict to
arrows already constructed by completion.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6: all lawful raw H correspond to the entire actual quotient FixedHom set. -/
def fixedHomEquiv (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :
    LawfulVariableMaps f D A B ≃ FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B) where
  toFun H := toFixedHom f D A B H.val H.property
  invFun g := ⟨fromFixedHomMaps f D A B g, fromFixedHom_preserves f D A B g⟩
  left_inv H := Subtype.ext (fromFixedHomMaps_toFixedHom f D A B H.val H.property)
  right_inv g := toFixedHom_fromFixedHom f D A B g

/-- Hom-equivalence API: the complete original model arrow is precisely the quotient-target construction. -/
theorem fixedHomEquiv_modelHom (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B) :
    (fixedHomEquiv f D A B H).modelHom = quotientModelHom f D A B H.val H.property := rfl

/-- Every component of the equivalent actual arrow retains the completed original raw value at every source sort. -/
theorem fixedHomEquiv_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D) (H : LawfulVariableMaps f D A B)
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (ClosedFixedTheory.pullbackObj_carrier D f B s)
      ((fixedHomEquiv f D A B H).modelHom.hom.onSort s x) = completeMaps f D A B H.val s x :=
  toFixedHom_apply f D A B H.val H.property s x

/-- Hom-equivalence API: the inverse reads exactly the original arrow's whole variable family. -/
theorem fixedHomEquiv_symm_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    ((fixedHomEquiv f D A B).symm g).val = fromFixedHomMaps f D A B g := rfl

end SHIGURE.SemanticChanges.LiteralMixed
