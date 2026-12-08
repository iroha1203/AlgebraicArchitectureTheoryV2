import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveDatumVertices

/-! # The original local datum at the actual unit-image vertex -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

local notation "Paths" n:max =>
  FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "namesAt" i:max =>
  RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K) (names i) (U.val i)

/-- At every original raw path vertex the native unit reads the original
retained datum and the actual unit-image fixed datum. -/
theorem supportedRawPathUnit_reduct (n : ℕ) (path : Paths n) (v : Fin (n + 1)) :
    let X := (path.vertex v).of
    let Y : FixedRetained.Models A U names R (coefficientImage R (𝟙 R) raw) X.base :=
      (originalCoefficientAt A U names R raw X.base (𝟙 R)).obj X.fiber
    let wholeImage := ((supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw (𝟙 R) n).obj path).vertex v
    wholeImage.of.obj = ⟨X.base, Y⟩ ∧
    (fixedReduct (P := (U.val X.base).selected) (namesAt X.base) R).map
        ((scalarUnit (U.val X.base).selected R).hom.app X.fiber.val) ≫ eqToHom X.fiber.property =
      eqToHom Y.property ≫ (originalDataUnitAt A U names R raw X.base X.fiber).hom := by
  exact ⟨supportedPathVertexAt_actual A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw (𝟙 R) n path v,
    originalCoefficientAt_unit_reduct A U names R raw (path.vertex v).of.base (path.vertex v).of.fiber⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
