import Formal.SHIGURE.Part1.NameOnlyInterpretations
import Formal.SHIGURE.Part1.TheorySortMaps

/-! # Actual reducts along typed primitive names

The real interpretation pullback equals the complete typed-name reduct,
including relation, partial domain, partial value and quantity data.
-/

universe u

namespace SHIGURE

open CategoryTheory

/-- Every actual structure satisfies the empty family of required Laws. -/
def Structure.emptyModel {K : Signature.{u}} (A : Structure K) : Model K.emptyTheory :=
  ⟨A, fun name => PEmpty.elim name⟩

namespace SignatureNames

variable {K L : Signature.{u}} {T : Theory.{u}}

/-- The actual pullback has the whole named reduct, by all positive formulas.
The proof recovers every primitive family, including dependent partial values. -/
theorem toInterpretation_pullback_obj_restrict (n : SignatureNames K T.signature) (A : Model T) :
    ((n.toInterpretation (T := T)).pullback.obj A).obj = n.restrict A.obj := by
  refine Structure.eq_of_formula_holds_iff rfl ?_
  intro Γ p xs
  have h := n.formulaComparison (T := T) p
  exact ((n.toInterpretation (T := T)).pullback_formula_iff A.obj A.property p xs).trans
    ((Iff.intro (h.1.sound A.obj A.property _) (h.2.sound A.obj A.property _)).trans
      (n.restrict_formula_iff A.obj p xs).symm)

/-- The actual quotient arrow from an empty-Law vocabulary into the ambient theory. -/
def ambientHom (n : SignatureNames K T.signature) : K.emptyTheory ⟶ T :=
  Theory.ofInterpretation (n.toInterpretation (T := T))

/-- An actual quotient name arrow between empty-Law theories. -/
def theoryHom (n : SignatureNames K L) : K.emptyTheory ⟶ L.emptyTheory :=
  n.ambientHom

/-- Reading the quotient pullback recovers the complete actual named reduct. -/
theorem ambientHom_pullback_obj_restrict (n : SignatureNames K T.signature) (A : Model T) :
    ((Theory.modelPullback n.ambientHom).obj A).obj = n.restrict A.obj :=
  n.toInterpretation_pullback_obj_restrict A

/-- The quotient name arrow retains the original sort map. -/
theorem ambientHom_sortMap (n : SignatureNames K T.signature) :
    Theory.sortMap n.ambientHom = n.onSort := rfl

end SignatureNames
end SHIGURE
