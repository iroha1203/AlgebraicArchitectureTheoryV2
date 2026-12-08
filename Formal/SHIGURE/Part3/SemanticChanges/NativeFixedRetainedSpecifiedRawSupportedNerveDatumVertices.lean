import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveDatumVertexObjects

/-! # The actual fixed models at the vertices of a supported coefficient path -/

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
local notation "Target" S:max data:max =>
  FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S data
local notation "image" b:max n:max =>
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n

/-- The actual path vertex has exactly its original index and the typed local
coefficient model at that index, as one equality of whole objects. -/
theorem supportedPathVertexAt_actual {S : CommAlgCat.{u} k}
    (b : R ⟶ S) (n : ℕ) (path : Paths n) (v : Fin (n + 1)) :
    let X := (path.vertex v).of
    let Y : FixedRetained.Models A U names S (coefficientImage R b raw) X.base :=
      (originalCoefficientAt A U names R raw X.base b).obj X.fiber
    (((image b n).obj path).vertex v).of.obj = ⟨X.base, Y⟩ :=
  (congrArg ObjectProperty.FullSubcategory.obj
    (supportedPathVertex_obj A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n path v)).trans
    (originalSupportedCoefficient_obj A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw b (path.vertex v).of)

/-- The twice-mapped vertex has exactly its original index and the typed fixed
model over the iterated coefficient datum. -/
theorem twiceSupportedPathVertexAt_actual {S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) (path : Paths n) (v : Fin (n + 1)) :
    let X := (path.vertex v).of
    let D := (admissibleDataChange b).obj (complete R raw)
    let E := (admissibleDataChange c).obj D
    let Y : FixedRetained.Models A U names S D.obj X.base :=
      (originalCoefficientAt A U names R raw X.base b).obj X.fiber
    let Z : FixedRetained.Models A U names T E.obj X.base :=
      (FixedRetained.nativeCoefficientAt A U names S D c X.base).obj Y
    let stage := supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw D c
    (stage.obj (((image b n).obj path).vertex v).of).obj = ⟨X.base, Z⟩ := by
  let D := (admissibleDataChange b).obj (complete R raw)
  let E := (admissibleDataChange c).obj D
  let first := (((image b n).obj path).vertex v).of
  let extendVertex (Y : Target S D.obj) : Target T E.obj :=
    ⟨Y.base, (FixedRetained.nativeCoefficientAt A U names S D c Y.base).obj Y.fiber⟩
  exact (supportedNativeCoefficient_obj A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw D c first).trans
      (congrArg extendVertex (supportedPathVertexAt_actual A U names (@kept) (@trees)
        (@keptRelations) (@keptPartials) R raw b n path v))

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
