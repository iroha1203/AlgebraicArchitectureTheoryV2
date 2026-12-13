import Formal.SHIGURE.Part3.SemanticChanges.SetContextCoefficientFamily
import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part1.NameOnlyComposition

/-! # The prescribed fixed vocabulary under actual native context restriction

A closed fixed vocabulary of the retained declarations determines its
inclusion in the larger context. The native declaration functor restricts
both the original fixed structure and every original fixed arrow.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetTotalConsumers

open CategoryTheory SetTheory Opposite
open DeclarationContext

variable {K : Signature.{u}} {P : PrimitivePresentation.{u}}
variable {U V : DeclarationContext P}

/-- The same fixed vocabulary as embedded through the native inclusion of retained declarations. -/
def retainedContextNames (inside : U ≤ V) (names : Subsignature K (Selected.signature U)) :
    Subsignature K (Selected.signature V) :=
  ⟨(Selected.namesOfLE inside).comp names.val,
    ⟨fun _ _ eq => names.property.1 (Subtype.ext (congrArg (fun s : Selected.SortName V => s.val) eq)),
     fun _ _ eq => names.property.2.1 (Subtype.ext (congrArg (fun f : Selected.Total V => f.val) eq)),
     fun _ _ eq => names.property.2.2.1 (Subtype.ext (congrArg (fun r : Selected.Rel V => r.val) eq)),
     fun _ _ eq => names.property.2.2.2.1 (Subtype.ext (congrArg (fun p : Selected.Partial V => p.val) eq)),
     fun _ _ eq => names.property.2.2.2.2
       (Subtype.ext (congrArg (fun q : Selected.Quantity V => q.val) eq))⟩⟩

/-- The complete fixed reduct of the actual named restriction is the prescribed original fixed structure. -/
def retainedContextModel (inside : U ≤ V) (names : Subsignature K (Selected.signature U))
    (data : Structure K) (A : FixedModel (Selected.theory V) (retainedContextNames inside names) data) :
    FixedModel (Selected.theory U) names data :=
  ⟨(Copying.restrictNativePresentation inside).obj A.model,
    ((Selected.namesOfLE inside).restrict_comp names.val A.model.obj).symm.trans A.fixed⟩

/-- On each retained designated sort the original native point map still has the same fixed identity. -/
def retainedContextModelHom (inside : U ≤ V) (names : Subsignature K (Selected.signature U))
    (data : Structure K) {A B : FixedModel (Selected.theory V) (retainedContextNames inside names) data}
    (g : A ⟶ B) : retainedContextModel inside names data A ⟶ retainedContextModel inside names data B :=
  FixedModel.Hom.mk ((Copying.restrictNativePresentation inside).map (FixedModel.Hom.modelHom g))
    (fun k x => FixedModel.Hom.fixes g k x)

/-- Restriction acts on the original whole fixed model category. -/
def retainedContextFixedRestriction (inside : U ≤ V) (names : Subsignature K (Selected.signature U))
    (data : Structure K) :
    FixedModel (Selected.theory V) (retainedContextNames inside names) data ⥤
      FixedModel (Selected.theory U) names data where
  obj := retainedContextModel inside names data
  map := retainedContextModelHom inside names data
  map_id A := FixedModel.Hom.ext ((Copying.restrictNativePresentation inside).map_id A.model)
  map_comp f g := FixedModel.Hom.ext ((Copying.restrictNativePresentation inside).map_comp
    (FixedModel.Hom.modelHom f) (FixedModel.Hom.modelHom g))

/-- Forgetting the restricted fixed data recovers the actual Part I restriction functor. -/
theorem retainedContextFixedRestriction_forget (inside : U ≤ V)
    (names : Subsignature K (Selected.signature U)) (data : Structure K) :
    retainedContextFixedRestriction inside names data ⋙ FixedModel.forget =
      FixedModel.forget ⋙ Selected.modelRestriction inside := by
  change FixedModel.forget ⋙ Copying.restrictNativePresentation inside =
    FixedModel.forget ⋙ Selected.modelRestriction inside
  rw [Copying.restrictNativePresentation_eq]

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Reading the actual restricted total object in its native model fiber retains the same entire fixed reduct. -/
theorem retainedContextFixedRestriction_total_obj {X Y : D.ClosedContextFamily} (inside : X ≤ Y)
    (i : J) (names : Subsignature K (Selected.signature (X.val i))) (data : Structure K)
    (A : FixedModel (Selected.theory (Y.val i)) (retainedContextNames (inside i) names) data) :
    HEq ((D.contextModelRestriction inside).obj
      (⟨i, A.model⟩ : TotalCategory (D.models Y).toPseudoFunctor')).fiber
      ((retainedContextFixedRestriction (inside i) names data).obj A).model := by
  have equal := congrArg (fun F => F.obj A) (retainedContextFixedRestriction_forget (inside i) names data)
  exact (D.contextModelRestriction_fiber inside ⟨i, A.model⟩).trans (heq_of_eq equal.symm)

/-- Native context transport commutes with the actual fiber inclusion of every
vertical arrow. Its original χ at the identity theory arrow cancels the
transport of the original theory unit against the new theory unit. -/
theorem nativeSetContextRestriction_vertical {X Y : D.ClosedContextFamily} (inside : X ≤ Y)
    (i : J) {A B : Model (Selected.theory (Y.val i))} (g : A ⟶ B) :
    (D.contextModelRestriction inside).map
        ((Pseudofunctor.CoGrothendieck.ι (D.models Y).toPseudoFunctor' i).map g) =
      (Pseudofunctor.CoGrothendieck.ι (D.models X).toPseudoFunctor' i).map
        ((Selected.modelRestriction (inside i)).map g) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
  rw [eqToHom_refl, Category.comp_id]
  apply eq_of_heq
  refine (D.contextModelRestriction_state inside
    ((Pseudofunctor.CoGrothendieck.ι (D.models Y).toPseudoFunctor' i).map g)).trans (heq_of_eq ?_)
  let F := D.contextCoefficientFamily
  let b := (homOfLE inside).op
  change (F.coefficientChange b i).map (g ≫ (F.theoryUnit (op Y) i).hom.app B) ≫
    (F.interchange b (𝟙 i)).hom.app B =
      (F.coefficientChange b i).map g ≫
        (F.theoryUnit (op X) i).hom.app ((F.coefficientChange b i).obj B)
  rw [Functor.map_comp, Category.assoc, F.interchange_theoryUnit]

/-- Use equality of functors to compare their images of a state map across dependent endpoints in
the restriction square of Setup 7.1. -/
private theorem functor_map_heq {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (e : F = G) {A B : C} (g : A ⟶ B) : HEq (F.map g) (G.map g) := by
  cases e
  rfl

/-- At every original theory index, the native total functor carries every
fixed vertical map to the actual fiber inclusion of its retained fixed map. -/
theorem retainedContextFixedRestriction_total_map {X Y : D.ClosedContextFamily} (inside : X ≤ Y)
    (i : J) (names : Subsignature K (Selected.signature (X.val i))) (data : Structure K)
    {A B : FixedModel (Selected.theory (Y.val i)) (retainedContextNames (inside i) names) data}
    (g : A ⟶ B) :
    HEq ((D.contextModelRestriction inside).map
      ((Pseudofunctor.CoGrothendieck.ι (D.models Y).toPseudoFunctor' i).map
        (FixedModel.Hom.modelHom g)))
      ((Pseudofunctor.CoGrothendieck.ι (D.models X).toPseudoFunctor' i).map
        (FixedModel.Hom.modelHom ((retainedContextFixedRestriction (inside i) names data).map g))) := by
  let I := Pseudofunctor.CoGrothendieck.ι (D.models X).toPseudoFunctor' i
  have same := congrArg (fun F => F ⋙ I)
    (retainedContextFixedRestriction_forget (inside i) names data)
  exact (heq_of_eq (nativeSetContextRestriction_vertical D inside i
    (FixedModel.Hom.modelHom g))).trans (functor_map_heq same g).symm

/-- Transport an isomorphism across equality of functors to compare the retained fiber and total
restriction on comparisons in Theorem 7.6. -/
private theorem functor_mapIso_heq {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (e : F = G) {A B : C} (g : A ≅ B) : HEq (F.mapIso g) (G.mapIso g) := by
  cases e
  rfl

/-- At each original theory index, actual context transport retains the entire
fixed endpoint comparison, including the independently read inverse. -/
theorem retainedContextFixedRestriction_total_iso {X Y : D.ClosedContextFamily} (inside : X ≤ Y)
    (i : J) (names : Subsignature K (Selected.signature (X.val i))) (data : Structure K)
    {A B : FixedModel (Selected.theory (Y.val i)) (retainedContextNames (inside i) names) data}
    (g : A ≅ B) :
    HEq ((D.contextModelRestriction inside).mapIso
      ((Pseudofunctor.CoGrothendieck.ι (D.models Y).toPseudoFunctor' i).mapIso
        (FixedModel.forget.mapIso g)))
      ((Pseudofunctor.CoGrothendieck.ι (D.models X).toPseudoFunctor' i).mapIso
        (FixedModel.forget.mapIso ((retainedContextFixedRestriction (inside i) names data).mapIso g))) := by
  let I := Pseudofunctor.CoGrothendieck.ι (D.models X).toPseudoFunctor' i
  have same := congrArg (fun F => F ⋙ I)
    (retainedContextFixedRestriction_forget (inside i) names data)
  have native :
      (D.contextModelRestriction inside).mapIso
        ((Pseudofunctor.CoGrothendieck.ι (D.models Y).toPseudoFunctor' i).mapIso
          (FixedModel.forget.mapIso g)) =
        (FixedModel.forget ⋙ Selected.modelRestriction (inside i) ⋙ I).mapIso g := by
    apply Iso.ext
    exact nativeSetContextRestriction_vertical D inside i (FixedModel.Hom.modelHom g.hom)
  exact (heq_of_eq native).trans (functor_mapIso_heq same g).symm

end SHIGURE.SemanticChanges.NativeSetTotalConsumers
