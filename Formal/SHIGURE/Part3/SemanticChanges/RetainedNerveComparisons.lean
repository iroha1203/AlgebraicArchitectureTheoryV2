import Formal.SHIGURE.Part3.SemanticChanges.TensorNerveTower
import Formal.SHIGURE.Part3.SemanticChanges.RetainedNerveReadback

/-! # Theorem 7.7. Compare retained paths by the actual coefficient cells -/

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

local notation "rows" => mixedCoefficientFamily (restrictedTheoryFunctor ident U)
local notation "native" =>
  SHIGURE.ConstrainedChanges.NativeDecoratedTransport.totalCoefficientFamily rows

/-- The actual scalar unit is the native coefficient unit after evaluation. -/
theorem retainedUnit_readback (n : ℕ) :
    retainedRawAmbientUnit ident names (@kept) U (@trees) R D n =
      readUnit (family n) (a := ⟨R⟩) (E := ambient[R,D] n) (one[R,D,𝟙 R] n) :=
  readUnit_nerve native n (a := ⟨R⟩) (E := ambient[R,D] n) (one[R,D,𝟙 R] n)
    (CoefficientTheoryFamily.nativeTotalUnit_eq rows R)

/-- Both legs here act on actual retained paths before comparing images. -/
theorem retainedTower_readback (n : ℕ) :
    compare[R,D,b,c] n =
      readTower (family n) b.toLoc c.toLoc (E := ambient[R,D] n)
        (one[R,D,b] n) (two[R,D,b,c] n) (one[R,D,b ≫ c] n) := by
  exact CoefficientTheoryFamily.nativeNerveTower rows b c n
    (L := maps[R,D,b] n) (M := maps[S,image[b,D],c] n)
    (E := ambient[R,D] n) (E₁ := ambient[S,image[b,D]] n)
    (E₂ := ambient[T,image[c,image[b,D]]] n)
    (D := maps[R,D,b ≫ c] n ⋙ ambient[T,image[b ≫ c,D]] n)
    (one[R,D,b] n) (one[S,image[b,D],c] n) (one[R,D,b ≫ c] n)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
