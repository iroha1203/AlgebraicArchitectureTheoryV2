import Formal.SHIGURE.Part3.SemanticChanges.RetainedRawEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientUnits
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Read the actual retained Tensor comparisons in the native nerve

## Implementation notes

Theorem 7.7 uses different fixed data on the iterated and direct paths.
Each leg first acts in the correct fixed fiber. Evaluation identifies the
existing unit and compositor with those of the restricted theory family.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (U : ChosenContextFamily ident)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

open EvaluatedTransport CategoryTheory.Bicategory

variable {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)

local notation "maps[" Q "," d "," f "]" =>
  retainedRawCoefficientPaths ident names (@kept) U (@trees) Q d f
local notation "one[" Q "," d "," f "]" =>
  retainedRawAmbientChange ident names (@kept) U (@trees) Q d f
local notation "ambient[" Q "," d "]" =>
  retainedRawAmbient ident names (@kept) U (@trees) Q d
local notation "image[" f "," d "]" => Functor.obj (fixedDataChange f) d

/-- The restricted theory family acts on every path and comparison. -/
def retainedNerveFamily (n : ℕ) : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat :=
  changeNerveFamily (SHIGURE.ConstrainedChanges.NativeDecoratedTransport.totalCoefficientFamily
    (chosenFullCoefficientFamily ident U)) n

local notation "family" n:max => retainedNerveFamily ident U n
local notation "scalar" f:max n:max =>
  changeNerveMap (mixedTotalCoefficientChange (restrictedTheoryFunctor ident U) f) n

/-- Evaluate the second change at the actual image of the first datum. -/
def retainedSecondReadback (n : ℕ) :
    (maps[R,D,b] n ⋙ maps[S,image[b,D],c] n) ⋙ ambient[T,image[c,image[b,D]]] n ≅
      (maps[R,D,b] n ⋙ ambient[S,image[b,D]] n) ⋙ scalar c n :=
  Functor.associator (maps[R,D,b] n) (maps[S,image[b,D],c] n) (ambient[T,image[c,image[b,D]]] n) ≪≫
    Functor.isoWhiskerLeft (maps[R,D,b] n)
    (one[S,image[b,D],c] n) ≪≫ (Functor.associator (maps[R,D,b] n) (ambient[S,image[b,D]] n) (scalar c n)).symm

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
