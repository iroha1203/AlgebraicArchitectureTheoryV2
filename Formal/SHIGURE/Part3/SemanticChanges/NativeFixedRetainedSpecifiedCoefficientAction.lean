import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedSpecifiedCoefficientCoherence

/-! # Specified coefficient action on retained fixed models -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

/-- The admissible shared datum as a model of its empty-law presentation. -/
def nativeDataModel (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    Specified.Models (RawShared.presentation (k := k) K) R :=
  ⟨data.obj, ⟨data.property, fun l => nomatch l⟩⟩

/-- The admissible restriction of the whole shared datum to the retained preimage. -/
def localDataAt (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) (i : J) :
    AdmissibleDiagrams R
      (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).selected.signature :=
  (admissibleFixedReduct (P := RawShared.presentation (k := k) K)
    (RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) R).obj (nativeDataModel R data)

/-- The underlying diagram of the admissible restriction is the retained datum. -/
theorem localDataAt_object (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) (i : J) :
    (localDataAt A U names R data i).obj =
      RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) R data.obj := rfl

/-- Restricting the actual scalar image agrees with changing coefficients after restriction. -/
private theorem localDataAt_coefficient {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (data : AdmissibleDiagrams R K) (i : J) :
    (admissibleDataChange b).obj (localDataAt A U names R data i) =
      localDataAt A U names S ((admissibleDataChange b).obj data) i := by
  let m := RetainedPointwise.Specified.sharedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)
  have square := Functor.congr_obj
    (admissibleFixedCoefficientSquare (P := RawShared.presentation (k := k) K) m b)
    (nativeDataModel R data)
  have nativeImage :
      (Specified.coefficientChange (RawShared.presentation (k := k) K) b).obj (nativeDataModel R data) =
        nativeDataModel S ((admissibleDataChange b).obj data) :=
    ObjectProperty.FullSubcategory.ext rfl
  exact square.trans (congrArg (admissibleFixedReduct (P := RawShared.presentation (k := k) K) m S).obj nativeImage)

section Coefficients
variable (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
  {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- Construct fixedness by passing through the admitted fixed fibers. -/
private def admittedCoefficientAt (i : J) : Models A U names R data.obj i ⥤
    Models A U names S ((admissibleDataChange b).obj data).obj i := by
  let n := RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
    (names i) (U.val i)
  let dR := localDataAt A U names R data i
  let dS := localDataAt A U names S ((admissibleDataChange b).obj data) i
  let M := admissibleDataChange
    (K := (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).selected.signature) b
  let middle : AdmissibleFixedModels (P := (U.val i).selected) n R dR ⥤
      AdmissibleFixedModels (P := (U.val i).selected) n S dS := by
    exact Functor.Fiber.inducedFunctor
      (F := Functor.Fiber.fiberInclusion ⋙ Specified.coefficientChange (U.val i).selected b) (by
        change Functor.Fiber.fiberInclusion ⋙
          (Specified.coefficientChange (U.val i).selected b ⋙ admissibleFixedReduct n S) = _
        rw [← admissibleFixedCoefficientSquare n b, ← Functor.assoc,
          Functor.Fiber.fiberInclusion_comp_eq_const]
        have constSquare :
            (Functor.const (AdmissibleFixedModels (P := (U.val i).selected) n R dR)).obj dR ⋙ M =
              (Functor.const (AdmissibleFixedModels (P := (U.val i).selected) n R dR)).obj (M.obj dR) :=
          Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id dR))
        exact constSquare.trans
          (congrArg ((Functor.const (AdmissibleFixedModels (P := (U.val i).selected) n R dR)).obj)
            (localDataAt_coefficient A U names b data i)))
  exact (originalFixedEquivalence (P := (U.val i).selected) n R dR).inverse ⋙ middle ⋙
    (originalFixedEquivalence (P := (U.val i).selected) n S dS).functor

/-- Forget the fixed fiber after admissible transport to recover the specified coefficient functor
at each theory in Setting 7.1. -/
private theorem admittedCoefficientAt_forget (i : J) :
    admittedCoefficientAt A U names R data b i ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.coefficientChange (U.val i).selected b := rfl

/-- Use the admissible lift to show the transported reduct is constant at the changed datum,
defining the native fiber action in Setting 7.1. -/
private theorem nativeCoefficientAt_reduct_const (i : J) :
    let n := RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)
    let d := RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names i) (U.val i) S ((admissibleDataChange b).obj data).obj
    ((Functor.Fiber.fiberInclusion : Models A U names R data.obj i ⥤ Specified.Models (U.val i).selected R) ⋙
      Specified.coefficientChange (U.val i).selected b) ⋙
        fixedReduct (P := (U.val i).selected) n S =
      (Functor.const (Models A U names R data.obj i)).obj d := by
  intro n d
  rw [← admittedCoefficientAt_forget A U names R data b i, Functor.assoc,
    Functor.Fiber.fiberInclusion_comp_eq_const
      (p := fixedReduct (P := (U.val i).selected) n S) (S := d)]
  rfl

/-- The native coefficient functor lands in the full independent fiber over the actual scalar image. -/
def nativeCoefficientAt (i : J) : Models A U names R data.obj i ⥤
    Models A U names S ((admissibleDataChange b).obj data).obj i :=
  Functor.Fiber.inducedFunctor (nativeCoefficientAt_reduct_const A U names R data b i)

/-- The underlying object is the original specified coefficient image. -/
theorem nativeCoefficientAt_object (i : J) (X : Models A U names R data.obj i) :
    ((nativeCoefficientAt A U names R data b i).obj X).val =
      (Specified.coefficientChange (U.val i).selected b).obj X.val := rfl

/-- The underlying map is the original specified coefficient image on every fixed map. -/
theorem nativeCoefficientAt_map (i : J) {X Y : Models A U names R data.obj i} (H : X ⟶ Y) :
    ((nativeCoefficientAt A U names R data b i).map H).val =
      (Specified.coefficientChange (U.val i).selected b).map H.val := rfl

/-- The coefficient action commutes with the two inclusions of the fixed fibers. -/
theorem nativeCoefficientAt_forget (i : J) :
    nativeCoefficientAt A U names R data b i ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.coefficientChange (U.val i).selected b := rfl

end Coefficients

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
