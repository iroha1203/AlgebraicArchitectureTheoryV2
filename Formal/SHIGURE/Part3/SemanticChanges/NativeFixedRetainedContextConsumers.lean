import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Original shared-fixed total models under retained contexts

Raw shared comparison supports generate the native context restriction on every
original fixed model and map, with values in the independent retained fixed rows.
-/

universe u j h
noncomputable section
open CategoryTheory




namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The original raw theory functor has the exact written representative at each original arrow. -/
private theorem original_rep_eq {i l : J} (f : i ⟶ l) :
    (A.rep f).arrow = A.theoryFunctor.map f := rfl

/-- The original raw shared comparison generates the actual whole fixed pullback before restricting any context. -/
private def fullFixedPullback {i l : J} (f : i ⟶ l) :
    FixedModels (names l) R data ⥤ FixedModels (names i) R data :=
  NativeFixedReduct.transport (fixedReduct (names l) R) (fixedReduct (names i) R)
    (modelPullback (A.rep f) R) (𝟭 _) (by
      simpa only [Functor.comp_id] using
        (fixedWitnessPullbackSquare (A.rep f) (names i) (names l) (kept f) R).symm) data

/-- The full fixed pullback retains exactly the original native action on every independent model and H. -/
private theorem full_fixed_pullback_forget {i l : J} (f : i ⟶ l) :
    fullFixedPullback names kept R data f ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ modelPullback (A.rep f) R := rfl

/-- The existing full total reduct reads the original native H and its raw shared-triangle equality transport. -/
private theorem original_total_reduct_map
    {X Y : TotalCategory (mixedSemantics A.theoryFunctor R)} (H : X ⟶ Y) :
    (fixedTotalReduct A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R).map H =
      (fixedReduct (names X.base) R).map H.fiber ≫
        (eqToIso ((fixedReductTransformation A.theoryFunctor names (fun f => A.rep f)
          (original_rep_eq (A := A)) kept R).naturality H.base.op)).hom.toNatTrans.app Y.fiber :=
  NativeFixedReduct.ordinary_total_reduct_map (mixedModels A.theoryFunctor R)
    (TensorStructure R K)
    (fixedReductTransformation A.theoryFunctor names (fun f => A.rep f)
      (original_rep_eq (A := A)) kept R) H

/-- The actual full-total shared identity condition is exactly the original fixed native H condition on its pulled-back endpoint. -/
private theorem original_total_fixed_iff
    (X Y : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data)
    (f : X.val.base ⟶ Y.val.base) (H : X.val.fiber ⟶ (modelPullback (A.rep f) R).obj Y.val.fiber) :
    NativeFixedReduct.Fixes
        (fixedTotalReduct A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R) X Y ⟨f,H⟩ ↔
      NativeFixedReduct.Fixes (fixedReduct (names X.val.base) R)
        (⟨X.val.fiber,X.property⟩ : FixedModels (names X.val.base) R data)
        ((fullFixedPullback names kept R data f).obj ⟨Y.val.fiber,Y.property⟩) H := by
  dsimp only [NativeFixedReduct.Fixes]
  rw [original_total_reduct_map]
  simp only [Category.assoc, eqToIso.hom, Cat.eqToHom_app, eqToHom_trans]
end SHIGURE.SemanticChanges.TensorTheory.FixedRetained


namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The original native restricted models form the existing ordinary context transformation at all original theory arrows. -/
private def nativeRestriction : mixedModels A.theoryFunctor R ⟶ chosenModels ident U R where
  app i := (modelPullback (U.val i.unop).inclusion R).toCatHom
  naturality {i l} f := by
    apply Cat.ext
    change modelPullback (A.rep f.unop) R ⋙ modelPullback (U.val l.unop).inclusion R =
      modelPullback (U.val i.unop).inclusion R ⋙
        modelPullback (restrictedInterpretation (A.rep f.unop) (U.val l.unop) (U.val i.unop)
          (U.property.1.representative f.unop)) R
    rw [modelPullback_comp, modelPullback_comp]
    apply modelPullback_eq
    apply RetainedPointwise.equivalent_of_programs
    exact restrictedPrograms_square (A.rep f.unop) (U.val l.unop) (U.val i.unop)
      (U.property.1.representative f.unop)

/-- The existing CoGrothendieck factory acts on every original native H by the generated context transformation. -/
private def nativeTotalRestriction : TotalCategory (mixedSemantics A.theoryFunctor R) ⥤
    TotalCategory (chosenModels ident U R).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map
    (NativeFixedReduct.ordinaryChange (nativeRestriction ident U R))

/-- Pointwise restriction keeps the actual shared preimage while retaining every original whole fixed model and H. -/
private def restrictAt (i : J) : FixedModels (names i) R data ⥤ Models ident U names R data i :=
  RetainedPointwise.retainedFixedModels (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) R data

/-- Forgetting the generated preimage fixedness retains the original native context functor. -/
private theorem restrict_at_forget (i : J) :
    restrictAt ident U names R data i ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ modelPullback (U.val i).inclusion R := rfl

/-- The same original native context square holds on all original fixed fibers, with no completion certificate as input. -/
private theorem fixed_restriction_square {i l : J} (f : i ⟶ l) :
    fullFixedPullback names kept R data f ⋙ restrictAt ident U names R data i =
      restrictAt ident U names R data l ⋙ pullback ident U names kept trees R data f := by
  apply RetainedPointwise.fixed_native_functor_eq
    (RetainedPointwise.retainedNames (K := sharedPrimitiveTheory (names i)) (names i) (U.val i)) R
    (RetainedPointwise.retainedData (K := sharedPrimitiveTheory (names i)) (names i) (U.val i) R data)
  rw [Functor.assoc, restrict_at_forget, ← Functor.assoc, full_fixed_pullback_forget, Functor.assoc,
    pullback_forget, ← Functor.assoc, restrict_at_forget, Functor.assoc]
  exact congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F)
    (congrArg Cat.Hom.toFunctor ((nativeRestriction ident U R).naturality f.op))

/-- Every original full fixed model is restricted to its actual independent retained fixed target object. -/
private def restrictedObject
    (X : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data) :
    Total ident U names kept trees R data :=
  ⟨X.val.base, (restrictAt ident U names R data X.val.base).obj ⟨X.val.fiber,X.property⟩⟩

/-- The original full-total identity condition generates its actual native fixed state map before context restriction. -/
private def originalFixedState
    {X Y : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data} (H : X ⟶ Y) :
    (⟨X.val.fiber,X.property⟩ : FixedModels (names X.val.base) R data) ⟶
      (fullFixedPullback names kept R data H.val.base).obj ⟨Y.val.fiber,Y.property⟩ :=
  ⟨H.val.fiber, (NativeFixedReduct.fixes_iff (fixedReduct (names X.val.base) R) _ _ _).1
    ((original_total_fixed_iff names kept R data X Y H.val.base H.val.fiber).1
      ((NativeFixedReduct.fixes_iff
        (fixedTotalReduct A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R) X Y H.val).2 H.property))⟩

/-- The original native H is mapped into the actual independent retained fixed total category using the raw-derived context square. -/
private def restrictedMap
    {X Y : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data} (H : X ⟶ Y) :
    restrictedObject ident U names kept trees R data X ⟶ restrictedObject ident U names kept trees R data Y :=
  ⟨H.val.base, (restrictAt ident U names R data X.val.base).map (originalFixedState names kept R data H) ≫
    eqToHom (Functor.congr_obj (fixed_restriction_square ident U names kept trees R data H.val.base)
      (⟨Y.val.fiber,Y.property⟩ : FixedModels (names Y.val.base) R data))⟩

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained



namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v j h

/-- Faithful component functors reflect the whole existing CoGrothendieck map:
the base is unchanged and the naturality isomorphism cancels on the state. -/
private theorem ordinaryTotalMap_faithful
    {I : Type j} [Category.{h} I] {F G : Iᵒᵖ ⥤ Cat.{v,u}}
    (α : F ⟶ G) (componentFaithful : ∀ i, (α.app i).toFunctor.Faithful) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).Faithful := by
  constructor
  intro X Y H K same
  have base : H.base = K.base :=
    congrArg (fun a => a.base) same
  rcases H with ⟨f, h⟩
  rcases K with ⟨g, k⟩
  dsimp only at base
  subst g
  letI := componentFaithful (op X.base)
  have mapped :
      (α.app (op X.base)).toFunctor.map h ≫
          ((ordinaryChange α).naturality f.op.toLoc).hom.toNatTrans.app Y.fiber =
        (α.app (op X.base)).toFunctor.map k ≫
          ((ordinaryChange α).naturality f.op.toLoc).hom.toNatTrans.app Y.fiber := by
    simpa only [eqToHom_refl, Category.comp_id] using
      (Pseudofunctor.CoGrothendieck.Hom.congr same)
  have states : h = k := (α.app (op X.base)).toFunctor.map_injective
    ((cancel_mono (((ordinaryChange α).naturality f.op.toLoc).hom.toNatTrans.app Y.fiber)).mp mapped)
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
  simpa only [eqToHom_refl, Category.comp_id] using states

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- Forgetting the generated retained fixedness is faithful on all independent
native total objects and all their native state maps. -/
private theorem forgetTotal_faithful :
    (forgetTotal ident U names kept trees R data).Faithful :=
  NativeFixedReduct.ordinaryTotalMap_faithful
    (forgetTransformation ident U names kept trees R data) (fun _ => inferInstance)

/-- The original restricted object forgets to exactly its whole native context
restriction; neither its original index nor its independent model is replaced. -/
private theorem forget_restrictedObject
    (X : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data) :
    (forgetTotal ident U names kept trees R data).obj
        (restrictedObject ident U names kept trees R data X) =
      (nativeTotalRestriction ident U R).obj X.val := rfl

/-- The raw-derived fixed restriction sends every original H to the same whole
native total arrow. Equality transports come only from the original context square. -/
private theorem forget_restrictedMap
    {X Y : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data}
    (H : X ⟶ Y) :
    (forgetTotal ident U names kept trees R data).map
        (restrictedMap ident U names kept trees R data H) =
      (nativeTotalRestriction ident U R).map H.val := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
  simp only [eqToHom_refl, Category.comp_id]
  simp only [forgetTotal, nativeTotalRestriction, NativeFixedReduct.ordinaryTotalMap_fiber]
  simp only [restrictedMap, forgetTransformation, Functor.toCatHom_toFunctor,
    Functor.map_comp, eqToHom_map]
  have raw :
      (Functor.Fiber.fiberInclusion : Models ident U names R data X.val.base ⥤ _).map
          ((restrictAt ident U names R data X.val.base).map (originalFixedState names kept R data H)) =
        (modelPullback (U.val X.val.base).inclusion R).map H.val.fiber := rfl
  rw [raw]
  simp only [nativeRestriction, Functor.toCatHom_toFunctor, Category.assoc, eqToHom_trans]

/-- Every original full fixed model and original fixed total H enters the full
independent retained fixed total category. The native functor laws are reflected
through the faithful target forgetting functor. -/
def contextRestriction :
    FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data ⥤
      Total ident U names kept trees R data where
  obj X := restrictedObject ident U names kept trees R data X
  map H := restrictedMap ident U names kept trees R data H
  map_id X := by
    letI := forgetTotal_faithful ident U names kept trees R data
    apply (forgetTotal ident U names kept trees R data).map_injective
    rw [forget_restrictedMap, Functor.map_id]
    exact (nativeTotalRestriction ident U R).map_id X.val
  map_comp H K := by
    letI := forgetTotal_faithful ident U names kept trees R data
    apply (forgetTotal ident U names kept trees R data).map_injective
    rw [forget_restrictedMap, Functor.map_comp, forget_restrictedMap, forget_restrictedMap]
    exact (nativeTotalRestriction ident U R).map_comp H.val K.val

/-- The original restricted object has exactly the whole native total readback. -/
theorem contextRestriction_obj
    (X : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data) :
    (forgetTotal ident U names kept trees R data).obj
        ((contextRestriction ident U names kept trees R data).obj X) =
      (nativeTotalRestriction ident U R).obj X.val := rfl

/-- Every original H has exactly the original whole native restriction readback. -/
theorem contextRestriction_map
    {X Y : FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data}
    (H : X ⟶ Y) :
    (forgetTotal ident U names kept trees R data).map
        ((contextRestriction ident U names kept trees R data).map H) =
      (nativeTotalRestriction ident U R).map H.val :=
  forget_restrictedMap ident U names kept trees R data H

/-- Object and whole-arrow readback identify the completed restriction followed
by forgetting with the original native restriction on every source-fixed object/H. -/
theorem contextRestriction_forget :
    contextRestriction ident U names kept trees R data ⋙ forgetTotal ident U names kept trees R data =
      Functor.Fiber.fiberInclusion ⋙ nativeTotalRestriction ident U R := by
  apply Functor.hext (fun _ => rfl)
  intro X Y H
  exact heq_of_eq (forget_restrictedMap ident U names kept trees R data H)

/-- Every original endpoint comparison and its inverse are mapped by the same actual retained context functor. -/
def contextChanges :
    ChangeGroupoid (FixedTotal A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R data) ⥤
      ChangeGroupoid (Total ident U names kept trees R data) :=
  mapChanges (contextRestriction ident U names kept trees R data)

/-- The whole original comparison is the native functor image, including all endpoint components. -/
theorem context_comparison
    {X Y : ChangeGroupoid (FixedTotal A.theoryFunctor names (fun f => A.rep f)
      (original_rep_eq (A := A)) kept R data)} (c : X ⟶ Y) :
    ((contextChanges ident U names kept trees R data).map c).iso =
      (contextRestriction ident U names kept trees R data).mapArrow.mapIso c.iso := rfl

/-- The original raw fixed-comparison classifier enters the actual independent target comparison classifier. -/
def contextOriginalComparison
    {X Y : Arrow (FixedTotal A.theoryFunctor names (fun f => A.rep f)
      (original_rep_eq (A := A)) kept R data)}
    (c : NativeFixedReduct.FixedTotalComparison
      (fixedTotalReduct A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R)
        data X Y) :
    TotalComparison (rows ident U names kept trees R data).toPseudoFunctor'
      ((contextRestriction ident U names kept trees R data).map X.hom)
      ((contextRestriction ident U names kept trees R data).map Y.hom) :=
  TotalComparison.ofArrowIso
    ((contextRestriction ident U names kept trees R data).mapArrow.mapIso
      (NativeFixedReduct.fixedComparisonToArrowIso
        (fixedTotalReduct A.theoryFunctor names (fun f => A.rep f) (original_rep_eq (A := A)) kept R)
          data c))

/-- Every length and every original chain comparison uses the same actual context functor. -/
def contextNerve (n : ℕ) :
    ChangeNerveGroupoid (FixedTotal A.theoryFunctor names (fun f => A.rep f)
      (original_rep_eq (A := A)) kept R data) n ⥤
      ChangeNerveGroupoid (Total ident U names kept trees R data) n :=
  changeNerveMap (contextRestriction ident U names kept trees R data) n

/-- The existing Segal isomorphism retains the original shared intermediate comparison. -/
def contextSegal (n : ℕ) :
    contextNerve ident U names kept trees R data (n + 2) ⋙
      (changeNerveSegalStep (Total ident U names kept trees R data) n).functor ≅
    (changeNerveSegalStep (FixedTotal A.theoryFunctor names (fun f => A.rep f)
      (original_rep_eq (A := A)) kept R data) n).functor ⋙
        changeNervePairMap (contextRestriction ident U names kept trees R data) n :=
  changeNerveSegalStep_naturality (contextRestriction ident U names kept trees R data) n

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained



namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe xS
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,xS} k J) (U : A.ContextFamily)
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

/-- The original representatives and their original unit/composition comparisons
supply the full theory functor; no finished functor is accepted as a premise. -/
def originalTheory : J ⥤ Presentation k where
  obj := A.presentation
  map f := (A.rep f).arrow
  map_id i := Quotient.sound ⟨⟨(A.unit i).program⟩, (A.unit i).relations, (A.unit i).partials⟩
  map_comp f g := Quotient.sound
    ⟨⟨(A.composition f g).program⟩, (A.composition f g).relations, (A.composition f g).partials⟩

/-- The full theory action has the exact originally supplied representative. -/
private theorem original_rep_eq {i l : J} (f : i ⟶ l) :
    (A.rep f).arrow = (originalTheory A).map f := rfl

/-- This is the existing full fixed total fiber on arbitrary original native data. -/
abbrev OriginalFixedTotal := FixedTotal (originalTheory A) names (fun f => A.rep f)
  (original_rep_eq A) kept keptRelations keptPartials R data

/-- Original total-program comparison and the two primitive-name triangles
produce the actual whole fixed pullback on every full native model/H. -/
private def fullFixedPullback {i l : J} (f : i ⟶ l) :
    FixedModels (P := A.presentation l) (names l) R data ⥤
      FixedModels (P := A.presentation i) (names i) R data :=
  NativeFixedReduct.transport
    (fixedReduct (P := A.presentation l) (names l) R)
    (fixedReduct (P := A.presentation i) (names i) R)
    (Specified.pullback (A.rep f) R) (𝟭 _) (by
      simpa only [Functor.comp_id] using
        (RawShared.fixedPullbackSquare (A.rep f) (names i) (names l)
          (kept f) (keptRelations f) (keptPartials f) R).symm) data

/-- Forgetting full fixedness keeps the same native specified pullback on all H. -/
private theorem full_fixed_pullback_forget {i l : J} (f : i ⟶ l) :
    fullFixedPullback A names kept keptRelations keptPartials R data f ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.pullback (A.rep f) R := rfl

/-- The original total reduct reads its whole native H followed by its original
raw shared-comparison transport, including relation and partial-name triangles. -/
private theorem original_total_reduct_map
    {X Y : TotalCategory (mixedSemantics (originalTheory A) R)} (H : X ⟶ Y) :
    (fixedTotalReduct (originalTheory A) names (fun f => A.rep f) (original_rep_eq A)
      kept keptRelations keptPartials R).map H =
      (fixedReduct (P := A.presentation X.base) (names X.base) R).map H.fiber ≫
        (eqToIso ((fixedReductTransformation (originalTheory A) names (fun f => A.rep f)
          (original_rep_eq A) kept keptRelations keptPartials R).naturality H.base.op)).hom.toNatTrans.app Y.fiber :=
  NativeFixedReduct.ordinary_total_reduct_map (mixedModels (originalTheory A) R)
    (TensorDomainStructure.Diagrams R K)
    (fixedReductTransformation (originalTheory A) names (fun f => A.rep f)
      (original_rep_eq A) kept keptRelations keptPartials R) H

/-- The whole original total fixed condition is exactly the native fixed-H
condition with its actual original pulled-back target. -/
private theorem original_total_fixed_iff
    (X Y : OriginalFixedTotal A names kept keptRelations keptPartials R data)
    (f : X.val.base ⟶ Y.val.base)
    (H : X.val.fiber ⟶ (Specified.pullback (A.rep f) R).obj Y.val.fiber) :
    NativeFixedReduct.Fixes
      (fixedTotalReduct (originalTheory A) names (fun f => A.rep f) (original_rep_eq A)
        kept keptRelations keptPartials R) X Y ⟨f,H⟩ ↔
      NativeFixedReduct.Fixes (fixedReduct (P := A.presentation X.val.base) (names X.val.base) R)
        (⟨X.val.fiber,X.property⟩ : FixedModels (P := A.presentation X.val.base) (names X.val.base) R data)
        ((fullFixedPullback A names kept keptRelations keptPartials R data f).obj ⟨Y.val.fiber,Y.property⟩) H := by
  dsimp only [NativeFixedReduct.Fixes]
  rw [original_total_reduct_map]
  simp only [Category.assoc, eqToIso.hom, Cat.eqToHom_app, eqToHom_trans]

/-- The whole original specified models restrict naturally to the actual native
chosen-context row; both primitive name families retain their original triangles. -/
private def nativeRestriction : mixedModels (originalTheory A) R ⟶ chosenModels A U R where
  app i := (Specified.pullback (U.val i.unop).inclusion R).toCatHom
  naturality {i l} f := by
    apply Cat.ext
    change Specified.pullback (A.rep f.unop) R ⋙ Specified.pullback (U.val l.unop).inclusion R =
      Specified.pullback (U.val i.unop).inclusion R ⋙
        Specified.pullback (restrictRepresentative (A.rep f.unop) (U.val l.unop) (U.val i.unop)
          (U.property.representative f.unop)) R
    rw [Specified.theory_composition, Specified.theory_composition]
    apply Specified.pullback_of_arrow_eq
    apply Quotient.sound
    refine ⟨?_, rfl, rfl⟩
    apply RetainedPointwise.equivalent_of_programs
    exact restrictedPrograms_square (A.rep f.unop).program
      (U.val l.unop).total (U.val i.unop).total (U.property.representative f.unop).programs

/-- The existing CoGrothendieck functor transports every original total object
and whole native H by that generated context transformation. -/
private def nativeTotalRestriction : TotalCategory (mixedSemantics (originalTheory A) R) ⥤
    TotalCategory (chosenModels A U R).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map (NativeFixedReduct.ordinaryChange (nativeRestriction A U R))

/-- The accepted pointwise factory sends all original fixed objects/H to the
entire independent specified retained fixed fiber on the same arbitrary raw data. -/
private def restrictAt (i : J) : FixedModels (P := A.presentation i) (names i) R data ⥤
    Models A U names R data i :=
  RetainedPointwise.Specified.retainedFixedModels
    (K := RawShared.presentation (k := k) K) (P := A.presentation i) (names i) (U.val i) R data

/-- Forgetting pointwise retained fixedness is the original whole native context restriction. -/
private theorem restrict_at_forget (i : J) :
    restrictAt A U names R data i ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ Specified.pullback (U.val i).inclusion R := rfl

/-- The fixed restriction square is derived from the original native context
square and faithful proof-forgetting; no completed square is an input. -/
private theorem fixed_restriction_square {i l : J} (f : i ⟶ l) :
    fullFixedPullback A names kept keptRelations keptPartials R data f ⋙ restrictAt A U names R data i =
      restrictAt A U names R data l ⋙ pullback A U names kept trees keptRelations keptPartials R data f := by
  apply fixed_native_functor_eq
    (RetainedPointwise.Specified.retainedNames (K := RawShared.presentation (k := k) K)
      (P := A.presentation i) (names i) (U.val i)) R
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (P := A.presentation i) (names i) (U.val i) R data)
  rw [Functor.assoc, restrict_at_forget, ← Functor.assoc, full_fixed_pullback_forget, Functor.assoc,
    pullback_forget, ← Functor.assoc, restrict_at_forget, Functor.assoc]
  exact congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F)
    (congrArg Cat.Hom.toFunctor ((nativeRestriction A U R).naturality f.op))

/-- Every component is the existing faithful fiber inclusion, so the shared
pure-section generic theorem gives whole-total faithfulness without a new proof. -/
private theorem forgetTotal_faithful :
    (forgetTotal A U names kept trees keptRelations keptPartials R data).Faithful :=
  NativeFixedReduct.ordinaryTotalMap_faithful
    (forgetTransformation A U names kept trees keptRelations keptPartials R data) (fun _ => inferInstance)

/-- Every original full fixed model enters the full independent retained target total. -/
private def restrictedObject (X : OriginalFixedTotal A names kept keptRelations keptPartials R data) :
    Total A U names kept trees keptRelations keptPartials R data :=
  ⟨X.val.base, (restrictAt A U names R data X.val.base).obj ⟨X.val.fiber,X.property⟩⟩

/-- Original whole-total fixedness produces the native fixed state before context restriction. -/
private def originalFixedState
    {X Y : OriginalFixedTotal A names kept keptRelations keptPartials R data} (H : X ⟶ Y) :
    (⟨X.val.fiber,X.property⟩ : FixedModels (P := A.presentation X.val.base) (names X.val.base) R data) ⟶
      (fullFixedPullback A names kept keptRelations keptPartials R data H.val.base).obj ⟨Y.val.fiber,Y.property⟩ :=
  ⟨H.val.fiber, (NativeFixedReduct.fixes_iff
    (fixedReduct (P := A.presentation X.val.base) (names X.val.base) R) _ _ _).1
      ((original_total_fixed_iff A names kept keptRelations keptPartials R data X Y H.val.base H.val.fiber).1
        ((NativeFixedReduct.fixes_iff
          (fixedTotalReduct (originalTheory A) names (fun f => A.rep f) (original_rep_eq A)
            kept keptRelations keptPartials R) X Y H.val).2 H.property))⟩

/-- The original native H maps into the entire independent retained fixed total,
using only its original full fixedness and the generated context square. -/
private def restrictedMap
    {X Y : OriginalFixedTotal A names kept keptRelations keptPartials R data} (H : X ⟶ Y) :
    restrictedObject A U names kept trees keptRelations keptPartials R data X ⟶
      restrictedObject A U names kept trees keptRelations keptPartials R data Y :=
  ⟨H.val.base, (restrictAt A U names R data X.val.base).map
      (originalFixedState A names kept keptRelations keptPartials R data H) ≫
    eqToHom (Functor.congr_obj
      (fixed_restriction_square A U names kept trees keptRelations keptPartials R data H.val.base)
      (⟨Y.val.fiber,Y.property⟩ : FixedModels (P := A.presentation Y.val.base) (names Y.val.base) R data))⟩

/-- Forgetting reads the same whole native restricted total H; both original
relation and partial preservation fields remain in that arrow's native type. -/
private theorem forget_restrictedMap
    {X Y : OriginalFixedTotal A names kept keptRelations keptPartials R data} (H : X ⟶ Y) :
    (forgetTotal A U names kept trees keptRelations keptPartials R data).map
        (restrictedMap A U names kept trees keptRelations keptPartials R data H) =
      (nativeTotalRestriction A U R).map H.val := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
  simp only [eqToHom_refl, Category.comp_id]
  simp only [forgetTotal, nativeTotalRestriction, NativeFixedReduct.ordinaryTotalMap_fiber]
  simp only [restrictedMap, forgetTransformation, Functor.toCatHom_toFunctor,
    Functor.map_comp, eqToHom_map]
  have raw :
      (Functor.Fiber.fiberInclusion : Models A U names R data X.val.base ⥤ _).map
        ((restrictAt A U names R data X.val.base).map
          (originalFixedState A names kept keptRelations keptPartials R data H)) =
      (Specified.pullback (U.val X.val.base).inclusion R).map H.val.fiber := rfl
  rw [raw]
  simp only [nativeRestriction, Functor.toCatHom_toFunctor, Category.assoc, eqToHom_trans]

/-- All original full specified fixed models/H restrict to the entire independent
retained fixed total. Identity and composition follow by faithful native readback. -/
def contextRestriction : OriginalFixedTotal A names kept keptRelations keptPartials R data ⥤
    Total A U names kept trees keptRelations keptPartials R data where
  obj X := restrictedObject A U names kept trees keptRelations keptPartials R data X
  map H := restrictedMap A U names kept trees keptRelations keptPartials R data H
  map_id X := by
    letI := forgetTotal_faithful A U names kept trees keptRelations keptPartials R data
    apply (forgetTotal A U names kept trees keptRelations keptPartials R data).map_injective
    rw [forget_restrictedMap, Functor.map_id]
    exact (nativeTotalRestriction A U R).map_id X.val
  map_comp H K := by
    letI := forgetTotal_faithful A U names kept trees keptRelations keptPartials R data
    apply (forgetTotal A U names kept trees keptRelations keptPartials R data).map_injective
    rw [forget_restrictedMap, Functor.map_comp, forget_restrictedMap, forget_restrictedMap]
    exact (nativeTotalRestriction A U R).map_comp H.val K.val

/-- Every original source index is retained by the actual whole-total restriction. -/
theorem contextRestriction_base (X : OriginalFixedTotal A names kept keptRelations keptPartials R data) :
    ((contextRestriction A U names kept trees keptRelations keptPartials R data).obj X).base = X.val.base := rfl

/-- Every original model restricts by the actual native specified-context functor. -/
theorem contextRestriction_obj (X : OriginalFixedTotal A names kept keptRelations keptPartials R data) :
    ((contextRestriction A U names kept trees keptRelations keptPartials R data).obj X).fiber.val =
      (Specified.pullback (U.val X.val.base).inclusion R).obj X.val.fiber := rfl

/-- Every original H has the same whole native total restriction after forgetting fixedness. -/
theorem contextRestriction_map
    {X Y : OriginalFixedTotal A names kept keptRelations keptPartials R data} (H : X ⟶ Y) :
    (forgetTotal A U names kept trees keptRelations keptPartials R data).map
        ((contextRestriction A U names kept trees keptRelations keptPartials R data).map H) =
      (nativeTotalRestriction A U R).map H.val :=
  forget_restrictedMap A U names kept trees keptRelations keptPartials R data H

/-- Whole object/H readback identifies the generated context restriction with the
existing native total context map, on the full original fixed source category. -/
theorem contextRestriction_forget :
    contextRestriction A U names kept trees keptRelations keptPartials R data ⋙
      forgetTotal A U names kept trees keptRelations keptPartials R data =
        Functor.Fiber.fiberInclusion ⋙ nativeTotalRestriction A U R := by
  apply Functor.hext (fun _ => rfl)
  intro X Y H
  exact heq_of_eq (forget_restrictedMap A U names kept trees keptRelations keptPartials R data H)

/-- Every independent original endpoint comparison and inverse is transported by
that same actual context functor, without new comparison/effectivity input. -/
def contextChanges : ChangeGroupoid (OriginalFixedTotal A names kept keptRelations keptPartials R data) ⥤
    ChangeGroupoid (Total A U names kept trees keptRelations keptPartials R data) :=
  mapChanges (contextRestriction A U names kept trees keptRelations keptPartials R data)

/-- All four original endpoint maps are the actual whole native functor images. -/
theorem context_comparison
    {X Y : ChangeGroupoid (OriginalFixedTotal A names kept keptRelations keptPartials R data)} (c : X ⟶ Y) :
    ((contextChanges A U names kept trees keptRelations keptPartials R data).map c).iso =
      (contextRestriction A U names kept trees keptRelations keptPartials R data).mapArrow.mapIso c.iso := rfl

/-- Every originally classified raw fixed comparison, including its original
shared endpoint identities, enters the actual target all-comparison classifier. -/
def contextOriginalComparison
    {X Y : Arrow (OriginalFixedTotal A names kept keptRelations keptPartials R data)}
    (c : NativeFixedReduct.FixedTotalComparison
      (fixedTotalReduct (originalTheory A) names (fun f => A.rep f) (original_rep_eq A)
        kept keptRelations keptPartials R) data X Y) :
    TotalComparison (rows A U names kept trees keptRelations keptPartials R data).toPseudoFunctor'
      ((contextRestriction A U names kept trees keptRelations keptPartials R data).map X.hom)
      ((contextRestriction A U names kept trees keptRelations keptPartials R data).map Y.hom) :=
  TotalComparison.ofArrowIso
    ((contextRestriction A U names kept trees keptRelations keptPartials R data).mapArrow.mapIso
      (NativeFixedReduct.fixedComparisonToArrowIso
        (fixedTotalReduct (originalTheory A) names (fun f => A.rep f) (original_rep_eq A)
          kept keptRelations keptPartials R) data c))

/-- The same actual whole native functor transports every chain length and all its comparisons. -/
def contextNerve (n : ℕ) :
    ChangeNerveGroupoid (OriginalFixedTotal A names kept keptRelations keptPartials R data) n ⥤
      ChangeNerveGroupoid (Total A U names kept trees keptRelations keptPartials R data) n :=
  changeNerveMap (contextRestriction A U names kept trees keptRelations keptPartials R data) n

/-- The original shared intermediate comparison in each Segal pair is preserved
by the existing all-chain naturality isomorphism of the same context functor. -/
def contextSegal (n : ℕ) :
    contextNerve A U names kept trees keptRelations keptPartials R data (n + 2) ⋙
        (changeNerveSegalStep (Total A U names kept trees keptRelations keptPartials R data) n).functor ≅
      (changeNerveSegalStep (OriginalFixedTotal A names kept keptRelations keptPartials R data) n).functor ⋙
        changeNervePairMap (contextRestriction A U names kept trees keptRelations keptPartials R data) n :=
  changeNerveSegalStep_naturality (contextRestriction A U names kept trees keptRelations keptPartials R data) n

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
