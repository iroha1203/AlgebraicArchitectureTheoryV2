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
at the translated sort and the actual theory compositor. The dependent carrier
types are compared using the original equality of the two total arrows. -/
theorem mixedNerveEdge_comp_onSort {n : ℕ}
    (X : ChangeNerveGroupoid (TotalCategory (mixedSemantics E R)) n)
    (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (s : (E.obj (X.of.obj i).base).signature.SortType) :
    let H := changeNerveEdge X i j hij
    let K := changeNerveEdge X j k hjk
    let L := ((mixedSemantics E R).map H.base.op.toLoc).toFunctor
    let κ := ((mixedSemantics E R).mapComp K.base.op.toLoc H.base.op.toLoc).inv.toNatTrans.app
      (X.of.obj k).fiber
    HEq ((changeNerveEdge X i k (hij.trans hjk)).fiber.hom.onSort s)
      (((κ.hom.onSort s).comp ((L.map K.fiber).hom.onSort s)).comp (H.fiber.hom.onSort s)) :=
  (congr_arg_heq (fun f : X.of.obj i ⟶ X.of.obj k => f.fiber.hom.onSort s)
      (changeNerveEdge_comp X i j k hij hjk).symm).trans
    (heq_of_eq (mixedTotal_comp_onSort (changeNerveEdge X i j hij) (changeNerveEdge X j k hjk) s))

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

private abbrev fixed := FixedTotal E names rep rep_eq kept R data

private noncomputable abbrev nativeInclusion :
    fixed E names rep rep_eq kept R data ⥤ TotalCategory (mixedSemantics E R) :=
  Functor.Fiber.fiberInclusion

private noncomputable abbrev nativeChain {n : ℕ}
    (X : FixedRawPaths E names rep rep_eq kept R data n) :=
  (changeNerveMap (nativeInclusion E names rep rep_eq kept R data) n).obj
    ((fixedRawPathsEquivalence E names rep rep_eq kept R data n).functor.obj X)

local notation "readChain[" X "]" => nativeChain E names rep rep_eq kept R data X

/-- On every original fixed raw path, evaluation of any composite returns
the original carrier composition, including the translated second carrier map. -/
theorem fixedRawPath_comp_onSort {n : ℕ} (X : FixedRawPaths E names rep rep_eq kept R data n)
    (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (s : (E.obj ((readChain[X]).of.obj i).base).signature.SortType) :
    type_of% (mixedNerveEdge_comp_onSort (readChain[X]) i j k hij hjk s) :=
  mixedNerveEdge_comp_onSort (readChain[X]) i j k hij hjk s

end Fixed
end SHIGURE.SemanticChanges.TensorTheory
