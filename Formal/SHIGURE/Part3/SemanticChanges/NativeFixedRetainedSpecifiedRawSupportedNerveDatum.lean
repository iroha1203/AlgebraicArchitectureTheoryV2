import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientTowerReduct
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveDatumVertices

/-! # Fixed local data of actual supported scalar towers -/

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

/-- On each original path vertex the native scalar tower reads the fixed data
of the actual supported sequential and direct images. -/
theorem supportedRawPathComposition_reduct {S T : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) (path : Paths n) (v : Fin (n + 1)) :
    let X := (path.vertex v).of
    let D := (admissibleDataChange b).obj (complete R raw)
    let E := (admissibleDataChange c).obj D
    let Xb : FixedRetained.Models A U names S D.obj X.base :=
      (originalCoefficientAt A U names R raw X.base b).obj X.fiber
    let Xbc : FixedRetained.Models A U names T E.obj X.base :=
      (FixedRetained.nativeCoefficientAt A U names S D c X.base).obj Xb
    let Xdirect : FixedRetained.Models A U names T (coefficientImage R (b ≫ c) raw) X.base :=
      (originalCoefficientAt A U names R raw X.base (b ≫ c)).obj X.fiber
    let actual {D : CommAlgCat.{u} k} (f : R ⟶ D) := ((supportedCoefficientPaths A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) R raw f n).obj path).vertex v
    let stage := supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw ((admissibleDataChange b).obj (complete R raw)) c
    (actual (b ≫ c)).of.obj = ⟨X.base, Xdirect⟩ ∧
    (stage.obj (actual b).of).obj = ⟨X.base, Xbc⟩ ∧
    (fixedReduct (P := (U.val X.base).selected) (namesAt X.base) T).map
        ((scalarTower (U.val X.base).selected b c).hom.app X.fiber.val) ≫ eqToHom Xdirect.property =
      eqToHom Xbc.property ≫
        (FixedRetained.nativeDataCompositionAt A U names X.base b c (complete R raw)).hom := by
  exact ⟨supportedPathVertexAt_actual A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw (b ≫ c) n path v,
    twiceSupportedPathVertexAt_actual A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw b c n path v,
    originalCoefficientAt_tower_reduct A U names R raw (path.vertex v).of.base b c
      (path.vertex v).of.fiber⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
