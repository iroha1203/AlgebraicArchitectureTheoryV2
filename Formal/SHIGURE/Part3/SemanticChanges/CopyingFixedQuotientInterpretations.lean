import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedTransport

/-! # The complete fixed copying reduct of a quotient theory triangle -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CopyingTheory

open AlgebraicGeometry CategoryTheory SHIGURE.Copying

variable {S T : Theory.{u}} {K : Signature.{u}} {X : Scheme.{u}}

/-- The shared-name triangle in the original quotient theories, as in the
under-category description of closed fixed theories. -/
def PreservesSharedTheoryTriangle (f : S ⟶ T)
    (left : Subsignature K S.signature) (right : Subsignature K T.signature) : Prop :=
  left.val.ambientHom ≫ f = right.val.ambientHom

/-- Literal primitive preservation supplies the representative-independent
shared-name triangle. -/
theorem LiteralSharedSyntax.quotient_triangle
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature} (h : LiteralSharedSyntax i left right) :
    PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right :=
  (Theory.ofInterpretation_comp _ _).trans
    ((Theory.ofInterpretation_eq_iff _ _).mpr h.interpretations_equivalent)

/-- The quotient triangle forces equality of all primitive structures in the
shared native copying reduct, independently of the chosen representative. -/
theorem quotientTriangle_reduct
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature}
    (h : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right)
    (B : Models T X) :
    restrictDeclarations left.val ((pullback i X).obj B).obj =
      restrictDeclarations right.val B.obj := by
  let l := left.val.toInterpretation (T := S)
  let r := right.val.toInterpretation (T := T)
  have equivalent : (i.comp l).Equivalent r :=
    (Theory.ofInterpretation_eq_iff _ _).mp
      ((Theory.ofInterpretation_comp l i).symm.trans h)
  calc
    _ = ((pullback l X).obj ((pullback i X).obj B)).obj :=
      (named_pullback_reduct left.val ((pullback i X).obj B)).symm
    _ = ((pullback (i.comp l) X).obj B).obj :=
      congrArg (fun F : Models T X ⥤ Models K.emptyTheory X => (F.obj B).obj)
        (pullback_composition l i)
    _ = ((pullback r X).obj B).obj :=
      congrArg (fun F : Models T X ⥤ Models K.emptyTheory X => (F.obj B).obj)
        (pullback_equivalent _ _ equivalent)
    _ = _ := named_pullback_reduct right.val B

/-- Pull back the actual native model of a fixed endpoint, with its original
whole shared structure fixed by the quotient triangle. -/
def fixedQuotientEndpoint
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature}
    (h : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right)
    {data : SheafStructure K (Scheme.zariskiTopology.over X)}
    (B : FixedCopyingModel right data) : FixedCopyingModel left data :=
  ⟨(pullback i X).obj B.model, (quotientTriangle_reduct h B.model).trans B.fixed⟩

end SHIGURE.SemanticChanges.CopyingTheory
