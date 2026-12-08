import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletion

/-! # The complete original fixed row embeds into its admissible completion -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

/-- The identity comparison of the underlying object lies in the fiber when the data coincide. -/
private theorem lift_identity_of_datum_eq {C D : Type*} [Category C] [Category D]
    {q : C ⥤ D} {a b : D} (same : a = b) {X Y : C} {f : X ⟶ Y}
    (lift : q.IsHomLift (𝟙 a) f) : q.IsHomLift (𝟙 b) f :=
  same ▸ lift

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)

section Fibers

variable (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K) (i : J)

/-- The original model and every native arrow acquire precisely the completed datum as fixedness. -/
def originalToCompletedAt :
    FixedRetained.Models A U names R raw i ⥤ FixedRetained.Models A U names R (complete R raw).obj i where
  obj X := ⟨X.val, X.property.trans (retainedData_complete_of_model R A U names raw i X).symm⟩
  map {X _} H := ⟨H.val, lift_identity_of_datum_eq
    (retainedData_complete_of_model R A U names raw i X).symm H.property⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- Between any original fixed endpoints, completion recovers exactly all of their native arrows. -/
def originalToCompletedAt_fullyFaithful :
    (originalToCompletedAt A U names R raw i).FullyFaithful where
  preimage {X _} H := ⟨H.val, lift_identity_of_datum_eq
    (retainedData_complete_of_model R A U names raw i X) H.property⟩
  map_preimage _ := Subtype.ext rfl
  preimage_map _ := Subtype.ext rfl

/-- The model and map functor retains the entire native object and arrow. -/
theorem originalToCompletedAt_forget :
    originalToCompletedAt A U names R raw i ⋙ Functor.Fiber.fiberInclusion =
      (Functor.Fiber.fiberInclusion :
        FixedRetained.Models A U names R raw i ⥤ Specified.Models (U.val i).selected R) := rfl

end Fibers

section Theory

variable
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

/-- The embedding acts on the full original row and commutes with the actual theory pullbacks. -/
def originalToCompletedRows :
    FixedRetained.rows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⟶
      FixedRetained.rows A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R (complete R raw).obj where
  app i := (originalToCompletedAt A U names R raw i.unop).toCatHom
  naturality {i l} f := by
    apply Cat.ext
    let n := RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (names l.unop) (U.val l.unop)
    let datum := RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names l.unop) (U.val l.unop) R (complete R raw).obj
    apply FixedRetained.fixed_native_functor_eq n R datum
    change (FixedRetained.pullback A U names (@kept) (@trees) (@keptRelations)
        (@keptPartials) R raw f.unop ⋙ originalToCompletedAt A U names R raw l.unop) ⋙
          Functor.Fiber.fiberInclusion =
      (originalToCompletedAt A U names R raw i.unop ⋙ FixedRetained.pullback A U names
        (@kept) (@trees) (@keptRelations) (@keptPartials) R (complete R raw).obj f.unop) ⋙
          Functor.Fiber.fiberInclusion
    rw [Functor.assoc, Functor.assoc, originalToCompletedAt_forget,
      FixedRetained.pullback_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f.unop,
      FixedRetained.pullback_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R (complete R raw).obj f.unop, ← Functor.assoc, originalToCompletedAt_forget]

/-- The original total category embeds by the natural transformation of the actual fixed rows. -/
def originalToCompletedTotal :
    FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⥤
      FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R (complete R raw).obj :=
  NativeFixedReduct.canonicalOrdinaryMap
    (originalToCompletedRows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw)

end Theory
end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
