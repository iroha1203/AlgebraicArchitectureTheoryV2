import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawPathEvaluation

/-! # Coefficient associativity on evaluated original raw paths -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization SHIGURE.ConstrainedChanges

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

local notation "family" n => originalAmbientNerveFamily A U n
local notation "evaluate" n =>
  originalRawAmbientNerveEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n

/-- The two pastings of native coefficient compositors agree on every original
raw nerve comparison, including the actual associator of the coefficient maps. -/
theorem originalRawPaths_coefficientAssociativity {S T V : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ V) (n : ℕ) :
    Functor.whiskerLeft (evaluate n)
      (((family n).mapComp b.toLoc c.toLoc).inv ▷ (family n).map d.toLoc ≫
        ((family n).mapComp (b.toLoc ≫ c.toLoc) d.toLoc).inv).toNatTrans =
    Functor.whiskerLeft (evaluate n)
      ((α_ ((family n).map b.toLoc) ((family n).map c.toLoc) ((family n).map d.toLoc)).hom ≫
        (family n).map b.toLoc ◁ ((family n).mapComp c.toLoc d.toLoc).inv ≫
        ((family n).mapComp b.toLoc (c.toLoc ≫ d.toLoc)).inv ≫
        (family n).map₂ (α_ b.toLoc c.toLoc d.toLoc).inv).toNatTrans :=
  congrArg (fun η => Functor.whiskerLeft (evaluate n) η.toNatTrans)
    ((family n).mapComp_assoc_left_inv b.toLoc c.toLoc d.toLoc)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
