import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedComparisonRecovery

/-! # Prescribed comparisons on the original polynomial carriers

The two shared identities are tested before any comparison is supplied.
Equality of the named carriers is forced by the fixed datum and the
interpretation. Its proof does not add data to the comparison.
-/

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- Construction 7.5. At every shared sort the actual map must be the
identity transported along the carrier equality from the common datum. -/
theorem fixes_iff_transport {A B : FixedTotal D U data} (H : A.val ⟶ B.val) :
    Fixes (totalReduct D U X) A B H ↔
      ∀ s : K.SortType, ∃ e, H.fiber.onSort ((U.names A.val.base).val.onSort s) = eqToHom e := by
  rw [fixes_iff_original_components D U]
  constructor
  · exact fun h s => ⟨_, h s⟩
  · intro h s
    obtain ⟨_, he⟩ := h s
    exact he

/-- Theorem 7.6, polynomial mode of Setting 7.1. For any pair of changes
there is exactly one comparison over the given theory and state isomorphisms
precisely when both original squares and both families of shared identities hold. -/
theorem comparison_iff_original_components (A B : ChangeGroupoid (FixedTotal D U data))
    (c : TotalComparisonData (chosenModels D U.ctx X).toPseudoFunctor'
      A.of.left.val A.of.right.val B.of.left.val B.of.right.val) :
    (∃! e : A ⟶ B, e.iso.hom.left.val = c.source.toHom ∧
      e.iso.hom.right.val = c.target.toHom) ↔
    (∃ q : c.TheorySquare A.of.hom.val B.of.hom.val,
      ∀ s, (c.rightState B.of.hom.val).onSort s ≫
        eqToHom (congrArg (fun f : A.of.left.val.base ⟶ B.of.right.val.base =>
          (((chosenModels D U.ctx X).map f.op).toFunctor.obj B.of.right.val.fiber).str.carrier s)
          q.symm) = (c.leftState A.of.hom.val).onSort s) ∧
    (∀ s : K.SortType, ∃ e, c.source.toHom.fiber.onSort
      ((U.names A.of.left.val.base).val.onSort s) = eqToHom e) ∧
    (∀ s : K.SortType, ∃ e, c.target.toHom.fiber.onSort
      ((U.names A.of.right.val.base).val.onSort s) = eqToHom e) := by
  rw [fixedComparison_iff (totalReduct D U X) data A B c,
    fixes_iff_transport D U, fixes_iff_transport D U]
  refine and_congr (exists_congr fun q => ?_) Iff.rfl
  unfold TotalComparisonData.StateSquare
  constructor
  · intro same s
    rw [← same, comp_onSort, eqToHom_onSort]
  · intro same
    apply LocallyFreePolynomialModels.Hom.ext
    funext s
    rw [comp_onSort, eqToHom_onSort]
    exact same s

end SHIGURE.PolynomialRealizations.FixedShared
