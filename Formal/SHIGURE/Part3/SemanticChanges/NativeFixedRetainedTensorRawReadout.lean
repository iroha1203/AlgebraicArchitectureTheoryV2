import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorRawPathLinearComposition

/-! # Original comparisons and carrier composition on all ordinary retained raw paths -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident) (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "rawArrows" => retainedRawArrowEquiv ident U names (@kept) (@trees) R D

/-- View an isomorphism between whole arrows as a morphism of the core in Construction 7.4 to
recover retained comparisons in Theorem 7.6. -/
private def arrowIsoEquivCoreHom {C : Type*} [Category C] {X Y : Arrow C} :
    (X ≅ Y) ≃ (Core.mk X ⟶ Core.mk Y) where
  toFun e := ⟨e⟩
  invFun e := e.iso
  left_inv _ := rfl
  right_inv e := by cases e; rfl

/-- Every independent original theory/state comparison is exactly a raw
comparison of its actual whole retained arrows. -/
def retainedRawComparisonEquiv (X Y : RawArrowPaths.Records rawArrows) :
    TotalComparison (rows ident U names (@kept) (@trees) R D).toPseudoFunctor'
      (rawArrows X).hom (rawArrows Y).hom ≃ (X ⟶ Y) :=
  ((comparisonEquiv ident U names (@kept) (@trees) R D (rawArrows X) (rawArrows Y)).trans
    arrowIsoEquivCoreHom).trans
      (InducedCategory.homEquiv (F := RawArrowPaths.coreObjects rawArrows) (X := X) (Y := Y)).symm

/-- Evaluate a supported retained path and forget its fixed structure so Theorem 7.7 can compute
composites on native tensor carriers. -/
private noncomputable abbrev nativeChain {n : ℕ}
    (X : retainedRawPaths ident names (@kept) U (@trees) R D n) :=
  (changeNerveMap (forgetTotal ident U names (@kept) (@trees) R D) n).obj
    ((retainedRawPathsEquivalence ident names (@kept) U (@trees) R D n).functor.obj X)

local notation "readChain[" X "]" => nativeChain ident U names (@kept) (@trees) R D X
local notation "edgeBase[" X "," i "," j "," h "]" =>
  Pseudofunctor.CoGrothendieck.Hom.base (changeNerveEdge (readChain[X]) i j h)

/-- Use the chosen context family's support in Setup 7.1 to restrict the representative of a theory
arrow before reading the translated sort. -/
private def retainedRepresentative {i j : J} (f : i ⟶ j) :
    Interpretation ((restrictedTheoryFunctor ident U).obj i) ((restrictedTheoryFunctor ident U).obj j) :=
  restrictedInterpretation (A.rep f) (U.val i) (U.val j) (U.property.1.representative f)

/-- Identify the supported representative with the restricted functor's arrow so the carrier formula
of Theorem 7.7 applies to the same index. -/
private theorem retainedRepresentative_eq {i j : J} (f : i ⟶ j) :
    (retainedRepresentative ident U f).arrow = (restrictedTheoryFunctor ident U).map f :=
  (restrictedTheoryFunctor_map ident U f).symm

/-- The projected composite of any two intervals in a retained raw path
is the translated second carrier map composed with the original first
carrier map after identifying its target along the retained representative. -/
theorem retainedRawPath_comp_onSort {n : ℕ}
    (X : retainedRawPaths ident names (@kept) U (@trees) R D n)
    (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k)
    (s : ((restrictedTheoryFunctor ident U).obj ((readChain[X]).of.obj i).base).signature.SortType) :
    type_of% (mixedNerveEdge_comp_onSort (E := restrictedTheoryFunctor ident U) (R := R)
      (readChain[X]) i j k hij hjk (retainedRepresentative ident U (edgeBase[X, i, j, hij]))
      (retainedRepresentative_eq ident U (edgeBase[X, i, j, hij])) s) :=
  mixedNerveEdge_comp_onSort (E := restrictedTheoryFunctor ident U) (R := R)
    (readChain[X]) i j k hij hjk (retainedRepresentative ident U (edgeBase[X, i, j, hij]))
    (retainedRepresentative_eq ident U (edgeBase[X, i, j, hij])) s

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
