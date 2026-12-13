import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryChanges
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedContextRestriction

/-! # Supported declaration restriction on the actual fixed-theory row

Use the original chosen interpretation family and its stored support tests.
The retained fixed vocabulary is the same named subsignature at both levels.
The under triangles state that the actual selected quotient interpretations
preserve this vocabulary. They do not assert a naturality or comparison
square between model categories. The native Set restriction square generates
that square, including its action on every original fixed Hom.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory Opposite SetTheory
open NativeSetTotalConsumers

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (S : ChosenInterpretations.{u} J)

/-- The selected theory at one original index, with its actual closed fixed subsignature. -/
def selectedFixedTheory (U : S.ClosedContextFamily) (i : J)
    (names : Subsignature K (DeclarationContext.Selected.signature (U.val i))) :
    ClosedFixedTheory K :=
  ⟨DeclarationContext.Selected.theory (U.val i), names⟩

/-- A supported selected interpretation preserves the fixed names in the quotient of actual interpretations. -/
abbrev PreservesNames (U : S.ClosedContextFamily)
    (names : ∀ i, Subsignature K (DeclarationContext.Selected.signature (U.val i))) :=
  ∀ {i k : J} (v : i ⟶ k),
    (names i).val.ambientHom ≫ (S.restrictedTheoryFunctor U.val U.property).map v =
      (names k).val.ambientHom

/-- The selected allowed indices act by exactly their original supported quotients in the fixed theory category. -/
def selectedFixedTheoryFunctor (U : S.ClosedContextFamily)
    (names : ∀ i, Subsignature K (DeclarationContext.Selected.signature (U.val i)))
    (fixed : PreservesNames S U names) : J ⥤ ClosedFixedTheory K where
  obj i := selectedFixedTheory S U i (names i)
  map v := ClosedFixedTheory.Hom.mk ((S.restrictedTheoryFunctor U.val U.property).map v) (fixed v)
  map_id i := ClosedFixedTheory.Hom.ext ((S.restrictedTheoryFunctor U.val U.property).map_id i)
  map_comp v w := ClosedFixedTheory.Hom.ext ((S.restrictedTheoryFunctor U.val U.property).map_comp v w)

/-- A closed inclusion retaining the original shared fixed vocabulary and each permitted selected fixed arrow. -/
structure Retained (U V : S.ClosedContextFamily) (inside : U ≤ V) where
  names : ∀ i, Subsignature K (DeclarationContext.Selected.signature (U.val i))
  smallFixed : PreservesNames S U names
  largeFixed : PreservesNames S V (fun i => retainedContextNames (inside i) (names i))

namespace Retained

variable {S} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- The original fixed-theory diagram on the larger context. -/
abbrev large : J ⥤ ClosedFixedTheory K :=
  selectedFixedTheoryFunctor S V (fun i => retainedContextNames (inside i) (R.names i)) R.largeFixed

/-- The fixed-theory diagram on the retained smaller context. -/
abbrev small : J ⥤ ClosedFixedTheory K :=
  selectedFixedTheoryFunctor S U R.names R.smallFixed

/-- The existing native restriction of fixed Set models, evaluated at the unchanged original index. -/
abbrev atIndex (i : J) : (R.large.obj i).fixedModels D ⥤ (R.small.obj i).fixedModels D :=
  retainedContextFixedRestriction (inside i) (R.names i) D

/-- At a common closed fixed theory and datum, lift equality of underlying models to compare objects
of the pullback square in Setup 7.1. -/
private theorem fixedModel_eq {P : ClosedFixedTheory K} {A B : P.fixedModels D}
    (same : A.model = B.model) : A = B := by
  cases A
  cases B
  cases same
  rfl

/-- Use faithful forgetting to lift the native functor equality to the entire fixed-model pullback
square of Setup 7.1. -/
private theorem fixedFunctor_eq {C : Type*} [Category* C] {P : ClosedFixedTheory K}
    {F G : C ⥤ P.fixedModels D} (same : F ⋙ FixedModel.forget = G ⋙ FixedModel.forget) :
    F = G := by
  have objects (A : C) : F.obj A = G.obj A := by
    apply fixedModel_eq D
    exact Functor.congr_obj same A
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply (FixedModel.forget (T := P.theory) (names := P.names) (data := D)).map_injective
  simpa only [Functor.comp_map, Functor.map_comp, eqToHom_map] using Functor.congr_hom same f

/-- The native declaration square lifts to all original fixed states. Its
source is the same literal restriction on the fixed vocabulary at both indices. -/
theorem pullback_square {i k : J} (v : i ⟶ k) :
    ClosedFixedTheory.pullback D (R.large.map v) ⋙ R.atIndex D i =
      R.atIndex D k ⋙ ClosedFixedTheory.pullback D (R.small.map v) := by
  apply fixedFunctor_eq D
  let pV := (V.property.representative v).restrictedInterpretation.pullback
  let pU := (U.property.representative v).restrictedInterpretation.pullback
  let rᵢ := DeclarationContext.Selected.modelRestriction (inside i)
  let rₖ := DeclarationContext.Selected.modelRestriction (inside k)
  calc
    _ = FixedModel.forget ⋙ (pV ⋙ rᵢ) := by
      rw [Functor.assoc, retainedContextFixedRestriction_forget, ← Functor.assoc,
        ClosedFixedTheory.pullback_forget, Functor.assoc]
      rfl
    _ = FixedModel.forget ⋙ (rₖ ⋙ pU) :=
      congrArg (fun F => FixedModel.forget ⋙ F) (S.model_restriction_square inside v)
    _ = _ := by
      rw [Functor.assoc, ClosedFixedTheory.pullback_forget]
      change FixedModel.forget ⋙ (rₖ ⋙ pU) =
        R.atIndex D k ⋙ (FixedModel.forget ⋙ pU)
      calc
        _ = (FixedModel.forget ⋙ rₖ) ⋙ pU := (Functor.assoc _ _ _).symm
        _ = (R.atIndex D k ⋙ FixedModel.forget) ⋙ pU :=
          congrArg (fun F => F ⋙ pU)
            (retainedContextFixedRestriction_forget (inside k) (R.names k) D).symm
        _ = _ := Functor.assoc _ _ _

/-- All permitted original interpretations commute with fixed-model declaration restriction. -/
def contextRowChange : row R.large D ⟶ row R.small D where
  app i := (R.atIndex D i.unop).toCatHom
  naturality {_i _k} v := Cat.ext (R.pullback_square D v.unop)

end Retained
end SHIGURE.SemanticChanges.NativeSetFixedTheory
