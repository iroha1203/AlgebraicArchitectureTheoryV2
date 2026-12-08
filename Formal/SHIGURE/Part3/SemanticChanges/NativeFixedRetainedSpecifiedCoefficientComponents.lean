import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientRows

/-! # Native readout of the specified retained coefficient comparison -/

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

section Coefficients
variable (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- The generated fixed coefficient comparison forgets to the original native component. -/
theorem nativeCoefficientChi_native {i l : J} (f : i ⟶ l)
    (Y : Models A U names R data.obj l) :
    ((nativeCoefficientChi A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data b f).hom.app Y).val =
      (eqToIso (Specified.coefficient_square
        (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) b)).hom.app Y.val := by
  exact (TensorTheory.FixedRetained.eqToIso_hom_app_eqToHom
    (Specified.coefficient_square
      (restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)) b) Y.val).symm

end Coefficients

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
