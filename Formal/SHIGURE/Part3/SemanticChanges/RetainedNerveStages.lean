import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientStages
import Formal.SHIGURE.Part3.SemanticChanges.RetainedNerveComparisons

/-! # Theorem 7.7. Read the retained stages as a family over the coefficient maps -/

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

local notation "family" n:max => retainedNerveFamily ident U n
local notation "two[" Q "," d "," f "," g "]" =>
  retainedSecondReadback ident names (@kept) U (@trees) Q d f g
local notation "compare[" Q "," d "," f "," g "]" =>
  retainedRawAmbientTower ident names (@kept) U (@trees) Q d f g

local notation "paths" n:max => retainedRawPaths ident names (@kept) U (@trees) R D n

/-- Source of every actual comparison in the common native nerve. -/
abbrev stageSource (n : ℕ) : paths n ⥤ (family n).obj ⟨R⟩ := ambient[R,D] n

/-- The first stage uses exactly the changed fixed datum. -/
abbrev stageOne (n : ℕ) (f : R ⟶ S) : paths n ⥤ (family n).obj ⟨S⟩ :=
  maps[R,D,f] n ⋙ ambient[S,image[f,D]] n

/-- The second stage uses the iterated datum, with no equality to the direct one. -/
abbrev stageTwo (n : ℕ) (f : R ⟶ S) (g : S ⟶ T) : paths n ⥤ (family n).obj ⟨T⟩ :=
  (maps[R,D,f] n ⋙ maps[S,image[f,D],g] n) ⋙ ambient[T,image[g,image[f,D]]] n

local notation "startAt" n:max => stageSource ident names (@kept) U (@trees) R D n
local notation "firstAt" n:max => stageOne ident names (@kept) U (@trees) R D n
local notation "secondAt" n:max => stageTwo ident names (@kept) U (@trees) R D n

/-- The actual first evaluation square, with the native scalar functor exposed. -/
abbrev stageOneRead (n : ℕ) (f : R ⟶ S) :
    (firstAt n) f ≅ startAt n ⋙ ((family n).map f.toLoc).toFunctor :=
  one[R,D,f] n

/-- The actual second square is based at the first image. -/
abbrev stageTwoRead (n : ℕ) (f : R ⟶ S) (g : S ⟶ T) :
    (secondAt n) f g ≅ (firstAt n) f ⋙ ((family n).map g.toLoc).toFunctor :=
  two[R,D,f,g] n

/-- Compare both actual paths in the common native target. -/
abbrev stageComparison (n : ℕ) (f : R ⟶ S) (g : S ⟶ T) :
    (secondAt n) f g ≅ (firstAt n) (f ≫ g) :=
  compare[R,D,f,g] n

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
