import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsReindex

/-! # Original ordinary tensor changes and their fixed paths

## Implementation notes

The raw records specify both fixed endpoints and the primitive linear maps.
The induced evaluation keeps those records as objects and reuses the original
arrow groupoid for composition and inversion. The inverse object equivalence
recovers the primitive data at the specified endpoints. Defining composition
and inversion directly on the records would repeat the original comparison laws.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory SHIGURE.ConstrainedChanges

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

local notation "Fixed" => FixedTotal E names rep rep_eq kept R data

/-- An original ordinary tensor change with independent fixed endpoints and its primitive linear family. -/
structure FixedRawChange where
  source : Fixed
  target : Fixed
  rawHom : FixedRawHom E names rep rep_eq kept R data source target

/-- The correspondence for the whole fixed H at each pair of endpoints gives all actual arrow objects. -/
def fixedRawArrowEquiv : FixedRawChange E names rep rep_eq kept R data ≃ Arrow Fixed where
  toFun X := Arrow.mk (fixedRawHomEquiv E names rep rep_eq kept R data X.source X.target X.rawHom)
  invFun X := ⟨X.left, X.right, (fixedRawHomEquiv E names rep rep_eq kept R data X.left X.right).symm X.hom⟩
  left_inv X := by
    rcases X with ⟨A, B, H⟩
    change FixedRawChange.mk A B
      ((fixedRawHomEquiv E names rep rep_eq kept R data A B).symm
        (fixedRawHomEquiv E names rep rep_eq kept R data A B H)) = _
    rw [Equiv.symm_apply_apply]
  right_inv X := by
    change Arrow.mk (fixedRawHomEquiv E names rep rep_eq kept R data X.left X.right
      ((fixedRawHomEquiv E names rep rep_eq kept R data X.left X.right).symm X.hom)) = X
    exact (congrArg Arrow.mk
      ((fixedRawHomEquiv E names rep rep_eq kept R data X.left X.right).apply_symm_apply X.hom)).trans
        (Arrow.mk_eq X)

/-- Recover the same fixed primitive record from every object of the actual change groupoid. -/
def fixedRawChangeOfCoreEquiv :
    FixedRawChange E names rep rep_eq kept R data ≃ ChangeGroupoid Fixed :=
  (fixedRawArrowEquiv E names rep rep_eq kept R data).trans
    { toFun := Core.mk
      invFun := Core.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The primitive records carry all invertible comparisons of their original fixed arrows. -/
abbrev FixedRawChangeGroupoid :=
  InducedCategory (ChangeGroupoid Fixed) (fixedRawChangeOfCoreEquiv E names rep rep_eq kept R data)

/-- The comparison and its inverse use the exact primitive record at each pair of endpoints. -/
def fixedRawChangeEquivalence :
    FixedRawChangeGroupoid E names rep rep_eq kept R data ≌ ChangeGroupoid Fixed :=
  Equivalence.induced (fixedRawChangeOfCoreEquiv E names rep rep_eq kept R data)

/-- Evaluate the whole primitive fixed change and every original comparison. -/
abbrev fixedRawChangeEvaluation :
    FixedRawChangeGroupoid E names rep rep_eq kept R data ⥤ ChangeGroupoid Fixed :=
  (fixedRawChangeEquivalence E names rep rep_eq kept R data).functor

/-- Compare each raw record through the complete theory/state data and both shared endpoint equations. -/
def fixedRawChangeComparisonEquiv (X Y : FixedRawChangeGroupoid E names rep rep_eq kept R data) :
    NativeFixedReduct.FixedTotalComparison (fixedTotalReduct E names rep rep_eq kept R) data
      (fixedRawArrowEquiv E names rep rep_eq kept R data X)
      (fixedRawArrowEquiv E names rep rep_eq kept R data Y) ≃ (X ⟶ Y) :=
  (NativeFixedReduct.fixedChangeHomEquiv (fixedTotalReduct E names rep rep_eq kept R) data
    ((fixedRawChangeEvaluation E names rep rep_eq kept R data).obj X)
    ((fixedRawChangeEvaluation E names rep rep_eq kept R data).obj Y)).trans
    (InducedCategory.homEquiv (F := fixedRawChangeOfCoreEquiv E names rep rep_eq kept R data)
      (X := X) (Y := Y)).symm

/-- Original paths retain the whole primitive changes and the specified endpoint isomorphisms in every degree. -/
abbrev FixedRawPaths (n : ℕ) :=
  GeneralChangePath (fixedRawChangeEvaluation E names rep rep_eq kept R data) n

/-- The actual ordinary tensor nerve is equivalent in every degree to paths of the original raw changes. -/
def fixedRawPathsEquivalence (n : ℕ) :
    FixedRawPaths E names rep rep_eq kept R data n ≌ ChangeNerveGroupoid Fixed n :=
  (changePathsReindex (fixedRawChangeEvaluation E names rep rep_eq kept R data) n).asEquivalence.trans
    (changeNervePathsEquivalence Fixed n).symm

/-- Reconstruction uses the original edge and both original endpoint identifications. -/
theorem fixedRawPathsEquivalence_functor (n : ℕ) :
    (fixedRawPathsEquivalence E names rep rep_eq kept R data n).functor =
      generalPathToChangeNerve Fixed (fixedRawChangeEvaluation E names rep rep_eq kept R data) n :=
  changePathsReindex_toNerve _ n

/-- The identification with the nerve preserves complete composite evaluation. -/
theorem fixedRawPaths_evaluate (n : ℕ) :
    (fixedRawPathsEquivalence E names rep rep_eq kept R data n).functor ⋙ changeNerveLongEdge Fixed n =
      generalPathEvaluate (fixedRawChangeEvaluation E names rep rep_eq kept R data) n := by
  rw [fixedRawPathsEquivalence_functor]
  exact generalPathToChangeNerve_evaluate Fixed _ n

end SHIGURE.SemanticChanges.TensorTheory
