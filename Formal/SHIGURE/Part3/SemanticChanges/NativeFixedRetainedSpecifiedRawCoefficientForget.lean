import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientForget

/-! # Exact comparison with the ambient coefficient action on original raw models -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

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
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

/-- The embedding and the original total have the same whole underlying
native objects and maps. -/
theorem originalToCompletedTotal_forget :
    originalToCompletedTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⋙
      FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R (complete R raw).obj =
      FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw := by
  let α := originalToCompletedRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  let ρC := FixedRetained.forgetTransformation A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R (complete R raw).obj
  let ρR := FixedRetained.forgetTransformation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  have row : α ≫ ρC = ρR := by
    apply NatTrans.ext
    funext i
    apply Cat.ext
    exact originalToCompletedAt_forget A U names R raw i.unop
  change Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange α) ⋙
      Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange ρC) =
    Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange ρR)
  rw [← Pseudofunctor.CoGrothendieck.map_comp_eq, ← NativeFixedReduct.ordinary_change_comp, row]

/-- The actual original coefficient action reads exactly the ambient
coefficient action, including its state on every original H. -/
theorem originalCoefficientChange_forget {S : CommAlgCat.{u} k} (b : R ⟶ S) :
    originalCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) b raw ⋙
      FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        S (coefficientImage R b raw) =
    FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⋙
      Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b := by
  let D : AdmissibleDiagrams R K := complete R raw
  let embed := originalToCompletedTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  let B := FixedRetained.nativeTotalCoefficientChange A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R D b
  let ρS := FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    S ((admissibleDataChange b).obj D).obj
  let ρD := FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R D.obj
  let ρR := FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  let C := Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b
  have coefficient : B ⋙ ρS = ρD ⋙ C :=
    FixedRetained.nativeTotalCoefficient_forget A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) b D
  have source : embed ⋙ ρD = ρR :=
    originalToCompletedTotal_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  calc
    _ = embed ⋙ (B ⋙ ρS) := Functor.assoc embed B ρS
    _ = embed ⋙ (ρD ⋙ C) := congrArg (fun F => embed ⋙ F) coefficient
    _ = (embed ⋙ ρD) ⋙ C := (Functor.assoc embed ρD C).symm
    _ = _ := congrArg (fun F => F ⋙ C) source

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
