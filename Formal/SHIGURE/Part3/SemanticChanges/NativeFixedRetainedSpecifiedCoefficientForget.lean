import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientTotals
import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTheoryRows
import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTotalSquare

/-! # Native ambient coefficient transport of the entire specified fixed total -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained

open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)

/-- Forgetting fixedness after the native coefficient action agrees with the
actual chosen-context ambient action on the entire total category. -/
theorem nativeTotalCoefficient_forget {R S : CommAlgCat.{u} k}
    (b : R ⟶ S) (data : AdmissibleDiagrams R K) :
    nativeTotalCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b ⋙
      forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S ((admissibleDataChange b).obj data).obj =
    forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj ⋙
      Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b := by
  let E := restrictedTheoryFunctor A U
  let α := nativeCoefficientRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b
  let ρR := forgetTransformation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj
  let ρS := forgetTransformation A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    S ((admissibleDataChange b).obj data).obj
  let D := (tensorRows k).reindex E.op
  let β := NativeFixedReduct.ordinaryTheoryRows D b
  have row : α ≫ ρS = ρR ≫ β := by
    apply NatTrans.ext
    funext i
    apply Cat.ext
    exact nativeCoefficientAt_forget A U names R data b i.unop
  have strong : NativeFixedReduct.ordinaryChange β = (Specified.mixedCoefficientFamily E).map b.toLoc :=
    NativeFixedReduct.ordinaryTheoryRows_strong D b
  rw [nativeTotalCoefficientChange_eq A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b]
  change Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange α) ⋙
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange ρS) =
    Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange ρR) ⋙
      Pseudofunctor.CoGrothendieck.map ((Specified.mixedCoefficientFamily E).map b.toLoc)
  rw [← strong]
  exact NativeFixedReduct.ordinaryTotalSquare row

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
