import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorRawPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorMixedLinearComposition

/-! # The original linear composite is read along every evaluated ordinary Tensor path -/

universe u j h

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory Opposite

section Native

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k}

/-- The original long edge reads the first carrier map followed by the second
at the sort translated by the first edge. The original arrow equality and
theory compositor supply the retyping of the carriers. -/
theorem mixedNerveEdge_comp_onSort {n : ℕ}
    (X : ChangeNerveGroupoid (TotalCategory (mixedSemantics E R)) n)
    (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (rep : Interpretation (E.obj (X.of.obj i).base) (E.obj (X.of.obj j).base))
    (rep_eq : rep.arrow = E.map (changeNerveEdge X i j hij).base)
    (s : (E.obj (X.of.obj i).base).signature.SortType) :
    let H := changeNerveEdge X i j hij
    let K := changeNerveEdge X j k hjk
    HEq ((changeNerveEdge X i k (hij.trans hjk)).fiber.hom.onSort s)
      ((K.fiber.hom.onSort (rep.toSubstitution.onSort s)).comp
        ((mixedStateAtRepresentative H rep rep_eq).hom.onSort s)) :=
  (congr_arg_heq (fun f : X.of.obj i ⟶ X.of.obj k => f.fiber.hom.onSort s)
      (changeNerveEdge_comp X i j k hij hjk).symm).trans
    (mixedTotal_comp_onSort_translated (changeNerveEdge X i j hij) (changeNerveEdge X j k hjk) rep rep_eq s)

end Native

section Fixed

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- Use the fiber over the shared datum retained by the chosen interpretations as the chain category
in Theorem 7.7. -/
private abbrev fixed := FixedTotal E names rep rep_eq kept R data

/-- Include the fixed fiber in the tensor total category to read the carrier maps of Theorem 7.7. -/
private noncomputable abbrev nativeInclusion :
    fixed E names rep rep_eq kept R data ⥤ TotalCategory (mixedSemantics E R) :=
  Functor.Fiber.fiberInclusion

/-- Evaluate a raw path over the retained datum and include its chain to compute arbitrary long
edges in Theorem 7.7. -/
private noncomputable abbrev nativeChain {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept R data n) :=
  (changeNerveMap (nativeInclusion E names rep rep_eq kept R data) n).obj
    ((fixedRawPathsEquivalence E names rep rep_eq kept R data n).functor.obj X)

local notation "readChain[" X "]" => nativeChain E names rep rep_eq kept R data X
local notation "edgeBase[" X "," i "," j "," h "]" =>
  Pseudofunctor.CoGrothendieck.Hom.base (changeNerveEdge (readChain[X]) i j h)

/-- On every original fixed raw path, evaluation of any composite returns
the original carrier composition, including the translated second carrier map. -/
theorem fixedRawPath_comp_onSort {n : ℕ} (X : FixedRawPaths E names rep rep_eq kept R data n)
    (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (s : (E.obj ((readChain[X]).of.obj i).base).signature.SortType) :
    type_of% (mixedNerveEdge_comp_onSort (readChain[X]) i j k hij hjk
      (rep (edgeBase[X, i, j, hij])) (rep_eq (edgeBase[X, i, j, hij])) s) :=
  mixedNerveEdge_comp_onSort (readChain[X]) i j k hij hjk
    (rep (edgeBase[X, i, j, hij])) (rep_eq (edgeBase[X, i, j, hij])) s

end Fixed
end SHIGURE.SemanticChanges.TensorTheory
