import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Independent primitive states of the retained specified tensor total -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory

/-- Passing through a native map equivalence keeps the original full fixed reduct equation. -/
def primitiveFiberHomEquiv {C D L : Type*} [Category C] [Category D]
    (p : C ⥤ D) {d : D} (X Y : p.Fiber d) (e : L ≃ (X.val ⟶ Y.val)) :
    {H : L // Fixes p X Y (e H)} ≃ (X ⟶ Y) :=
  (e.subtypeEquiv (fun _ => Iff.rfl)).trans (homEquiv p X Y).symm

end SHIGURE.SemanticChanges.NativeFixedReduct

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x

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
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

/-- Restrict the chosen representative using its context support to specify the translation for
primitive state maps in Construction 7.5. -/
private abbrev rawRepresentative {i l : J} (f : i ⟶ l) :=
  restrictRepresentative (A.rep f) (U.val i) (U.val l) (U.property.representative f)

/-- Use the retained names at the source theory to test the shared identity on each primitive state
map in Construction 7.5. -/
private abbrev rawNamedReduct (i : J) :=
  fixedReduct (P := (U.val i).selected)
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names i) (U.val i)) R

/-- The independent linear family, its translated whole-submodule laws, and the full shared identity. -/
abbrev RawState {i l : J} (f : i ⟶ l)
    (X : Models A U names R data i) (Y : Models A U names R data l) :=
  {H : PrimitiveModelMap (rawRepresentative A U f) X.val Y.val //
    NativeFixedReduct.Fixes (rawNamedReduct A U names R i) X
      ((pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f).obj Y)
      H.toModelHom}

/-- The fixed native state and its original primitive maps determine one another. -/
def rawStateEquiv {i l : J} (f : i ⟶ l)
    (X : Models A U names R data i) (Y : Models A U names R data l) :
    RawState A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f X Y ≃
      (X ⟶ (pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f).obj Y) :=
  NativeFixedReduct.primitiveFiberHomEquiv (rawNamedReduct A U names R i) X
    ((pullback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f).obj Y)
    (PrimitiveModelMap.modelHomEquiv (rawRepresentative A U f) X.val Y.val)

/-- Evaluating a raw state preserves its original underlying map before forgetting fixedness. -/
theorem rawStateEquiv_native {i l : J} (f : i ⟶ l)
    (X : Models A U names R data i) (Y : Models A U names R data l)
    (H : RawState A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f X Y) :
    (rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data f X Y H).val =
      H.val.toModelHom := rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
