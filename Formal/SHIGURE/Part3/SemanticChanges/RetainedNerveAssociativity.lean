import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientStages
import Formal.SHIGURE.Part3.SemanticChanges.RetainedNerveStages

/-! # Theorem 7.7. Associativity of three retained coefficient stages -/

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
local notation "ambient[" Q "," d "]" =>
  retainedRawAmbient ident names (@kept) U (@trees) Q d
local notation "image[" f "," d "]" => Functor.obj (fixedDataChange f) d
local notation "family" n:max => retainedNerveFamily ident U n
local notation "startAt" n:max => stageSource ident names (@kept) U (@trees) R D n
local notation "firstAt" n:max => stageOne ident names (@kept) U (@trees) R D n
local notation "secondAt" n:max => stageTwo ident names (@kept) U (@trees) R D n
local notation "oneAt" n:max => stageOneRead ident names (@kept) U (@trees) R D n
local notation "twoAt" n:max => stageTwoRead ident names (@kept) U (@trees) R D n
local notation "pairAt" n:max => stageComparison ident names (@kept) U (@trees) R D n

/-- The original comparison is the cell of the family of actual stages. -/
theorem stageComparison_read (n : ℕ) :
    (pairAt n) b c = readTower (family n) b.toLoc c.toLoc (E := startAt n)
      ((oneAt n) b) ((twoAt n) b c) ((oneAt n) (b ≫ c)) :=
  retainedTower_readback ident names (@kept) U (@trees) R D b c n

variable {V : CommAlgCat.{u} k} (d : T ⟶ V)

local notation "Db" => image[b,D]
local notation "Dbc" => image[c,Db]
local notation "first" n:max => maps[R,D,b] n
local notation "second" n:max => maps[S,Db,c] n

/-- Read the last of three successive changes from the actual two-stage image. -/
def retainedThirdReadback (n : ℕ) :
    ((first n ⋙ second n) ⋙ maps[T,Dbc,d] n) ⋙ ambient[V,image[d,Dbc]] n ≅
      (secondAt n) b c ⋙ ((family n).map d.toLoc).toFunctor :=
  Functor.associator (first n ⋙ second n) (maps[T,Dbc,d] n) (ambient[V,image[d,Dbc]] n) ≪≫
    Functor.isoWhiskerLeft (first n ⋙ second n) (retainedRawAmbientChange ident names (@kept) U (@trees) T Dbc d n) ≪≫
    (Functor.associator (first n ⋙ second n) (ambient[T,Dbc] n) ((family n).map d.toLoc).toFunctor).symm

local notation "third" n:max => retainedThirdReadback ident names (@kept) U (@trees) R D b c d n

/-- First combine the first two changes, then compare to the direct image. -/
def retainedTowerLeft (n : ℕ) :=
    third n ≪≫ Functor.isoWhiskerRight ((pairAt n) b c) ((family n).map d.toLoc).toFunctor ≪≫
      ((twoAt n) (b ≫ c) d).symm ≪≫ (pairAt n) (b ≫ c) d

/-- First combine the last two changes, then apply the base associator. -/
def retainedTowerRight (n : ℕ) :=
    readTower (family n) c.toLoc d.toLoc (E := (firstAt n) b)
      ((twoAt n) b c) (third n) ((twoAt n) b (c ≫ d)) ≪≫
      (pairAt n) b (c ≫ d) ≪≫ (oneAt n) (b ≫ (c ≫ d)) ≪≫
      Functor.isoWhiskerLeft (startAt n)
        (Cat.Hom.toNatIso ((family n).map₂Iso (α_ b.toLoc c.toLoc d.toLoc))).symm ≪≫
      ((oneAt n) ((b ≫ c) ≫ d)).symm

/-- The first two stages and the last two stages yield the same comparison,
including the transport between the two bracketings of the coefficient map. -/
theorem retainedTower_assoc (n : ℕ) :
    retainedTowerLeft ident names (@kept) U (@trees) R D b c d n =
      retainedTowerRight ident names (@kept) U (@trees) R D b c d n := by
  exact readStages_assoc (family n) (R := R) (startAt n)
    (fun f => (firstAt n) f) (fun f g => (secondAt n) f g)
    (fun f => (oneAt n) f) (fun f g => (twoAt n) f g)
    (fun f g => (pairAt n) f g) b c d (third n)
    (fun f g => stageComparison_read ident names (@kept) U (@trees) R D f g n)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
