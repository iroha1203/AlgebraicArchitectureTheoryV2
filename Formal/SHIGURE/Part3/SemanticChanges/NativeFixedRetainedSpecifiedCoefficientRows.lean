import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberPointwiseComparison

/-! # Specified coefficient comparison on the full retained row -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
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

/-- Paste two commuting squares with the same intermediate inclusion. -/
private theorem comp_forget {C D E C' D' E' : Type*}
    [Category C] [Category D] [Category E] [Category C'] [Category D'] [Category E']
    {F : C ⥤ D} {G : D ⥤ E} {I : C ⥤ C'} {Q : D ⥤ D'} {P : E ⥤ E'}
    {F' : C' ⥤ D'} {G' : D' ⥤ E'}
    (hf : F ⋙ Q = I ⋙ F') (hg : G ⋙ P = Q ⋙ G') :
    (F ⋙ G) ⋙ P = I ⋙ (F' ⋙ G') := by
  rw [Functor.assoc, hg, ← Functor.assoc, hf, Functor.assoc]

section Coefficients
variable (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- On the two independent fixed fibers, the two ways around the native coefficient square agree. -/
theorem nativeCoefficientSquare {i l : J} (f : i ⟶ l) :
    pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj f ⋙
        nativeCoefficientAt A U names R data b i =
      nativeCoefficientAt A U names R data b l ⋙
        pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S
          ((admissibleDataChange b).obj data).obj f := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) S
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names i) (U.val i) S ((admissibleDataChange b).obj data).obj)
  let rep := restrictRepresentative (A.rep f) (U.val i) (U.val l)
    (U.property.representative f)
  let inclusion : Models A U names R data.obj l ⥤ Specified.Models (U.val l).selected R :=
    Functor.Fiber.fiberInclusion
  have left := comp_forget
    (pullback_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj f)
    (nativeCoefficientAt_forget A U names R data b i)
  have right := comp_forget
    (nativeCoefficientAt_forget A U names R data b l)
    (pullback_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S
      ((admissibleDataChange b).obj data).obj f)
  have middle := congrArg (fun F => inclusion ⋙ F) (Specified.coefficient_square rep b)
  exact left.trans (middle.trans right.symm)

/-- Coefficient change defines a natural transformation on all original retained fixed rows. -/
def nativeCoefficientRows :
    rows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj ⟶
      rows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S
        ((admissibleDataChange b).obj data).obj where
  app X := (nativeCoefficientAt A U names R data b X.unop).toCatHom
  naturality {X Y} f := by
    apply Cat.ext
    exact nativeCoefficientSquare A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
      R data b f.unop

/-- The coefficient comparison on any arrow of the original theory category. -/
def nativeCoefficientChi {i l : J} (f : i ⟶ l) :
    pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj f ⋙
        nativeCoefficientAt A U names R data b i ≅
      nativeCoefficientAt A U names R data b l ⋙
        pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S
          ((admissibleDataChange b).obj data).obj f :=
  TensorTheory.FixedRetained.fiberPointwiseComparison
    (nativeCoefficientSquare A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
      R data b f) (fun X => Functor.congr_obj (Specified.coefficient_square
        (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) b) X.val)

/-- The pointwise comparison is exactly the naturality cell of the actual full row. -/
theorem nativeCoefficientChi_eq_row_cell {i l : J} (f : i ⟶ l) :
    nativeCoefficientChi A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b f =
      Cat.Hom.toNatIso (eqToIso
        ((nativeCoefficientRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
          R data b).naturality f.op)) := by
  unfold nativeCoefficientChi
  rw [TensorTheory.FixedRetained.fiberPointwiseComparison_eqToIso]
  exact (TensorTheory.FixedRetained.cat_eqToNatIso
    ((nativeCoefficientRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
      R data b).naturality f.op)).symm

/-- The fixed coefficient comparison is natural in every fixed map. -/
theorem nativeCoefficientChi_allH {i l : J} (f : i ⟶ l)
    {X Y : Models A U names R data.obj l} (H : X ⟶ Y) :
    (pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data.obj f ⋙
      nativeCoefficientAt A U names R data b i).map H ≫
        (nativeCoefficientChi A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b f).hom.app Y =
      (nativeCoefficientChi A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b f).hom.app X ≫
        (nativeCoefficientAt A U names R data b l ⋙
          pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S ((admissibleDataChange b).obj data).obj f).map H :=
  (nativeCoefficientChi A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b f).hom.naturality H

end Coefficients

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
