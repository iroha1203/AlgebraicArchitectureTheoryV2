import Formal.SHIGURE.Part3.SemanticChanges.RetainedNerveComparisons

/-! # Theorem 7.7. The unit laws for retained Tensor paths -/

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

local notation "act" f:max n:max =>
  changeNerveMap (mixedTotalCoefficientChange (restrictedTheoryFunctor ident U) f) n
local notation "source" n:max => retainedRawAmbientUnit ident names (@kept) U (@trees) R D n

/-- Removing the identity change at the source uses the original retained unit. -/
theorem retainedTower_left (n : ℕ) :
    compare[R,D,𝟙 R,b] n =
      two[R,D,𝟙 R,b] n ≪≫ Functor.isoWhiskerRight (source n) (act b n) ≪≫
        Functor.isoWhiskerLeft (ambient[R,D] n)
          (Cat.Hom.toNatIso ((family n).map₂Iso (λ_ b.toLoc))).symm ≪≫
        (one[R,D,𝟙 R ≫ b] n).symm := by
  refine (retainedTower_readback ident names (@kept) U (@trees) R D (𝟙 R) b n).trans ?_
  exact readTower_left (family n) b.toLoc (E := ambient[R,D] n)
    (one[R,D,𝟙 R] n) (two[R,D,𝟙 R,b] n) (one[R,D,𝟙 R ≫ b] n)
    (retainedUnit_readback ident names (@kept) U (@trees) R D n)

/-- The target unit acts on the actual first image, including all comparisons. -/
theorem retainedTower_right (n : ℕ) :
    compare[R,D,b,𝟙 S] n =
      readUnit (family n) (a := ⟨S⟩)
        (E := maps[R,D,b] n ⋙ ambient[S,image[b,D]] n) (two[R,D,b,𝟙 S] n) ≪≫
        one[R,D,b] n ≪≫ Functor.isoWhiskerLeft (ambient[R,D] n)
          (Cat.Hom.toNatIso ((family n).map₂Iso (ρ_ b.toLoc))).symm ≪≫
        (one[R,D,b ≫ 𝟙 S] n).symm := by
  refine (retainedTower_readback ident names (@kept) U (@trees) R D b (𝟙 S) n).trans ?_
  exact readTower_right (family n) b.toLoc (E := ambient[R,D] n)
    (one[R,D,b] n) (two[R,D,b,𝟙 S] n) (one[R,D,b ≫ 𝟙 S] n)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
