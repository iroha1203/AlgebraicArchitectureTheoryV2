import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # Original shared-fixed total models under retained contexts

Raw shared comparison supports generate the native context restriction on every
original fixed model and map, with values in the independent retained fixed rows.
-/

universe u v j h
noncomputable section
open CategoryTheory





namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
universe uE vE jE hE

/-- The existing ordinary map is the whole edge with its original native state
and the single equality transport read by ordinaryTotalMap_fiber. -/
private theorem ordinaryMap_as_edge
    {I : Type jE} [Category.{hE} I] {F G : Iᵒᵖ ⥤ Cat.{vE,uE}}
    (α : F ⟶ G) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map H =
      (⟨H.base, (α.app (op X.base)).toFunctor.map H.fiber ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor
          (α.naturality H.base.op)) Y.fiber)⟩ :
        (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).obj X ⟶
          (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).obj Y) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact ordinaryTotalMap_fiber α H


/-- A component map readout determines the whole ordinary image of an edge
whose endpoint transport comes from its original pointwise square. The final
endpoint equality is arbitrary: proof irrelevance identifies its transport. -/
private theorem ordinaryMap_transported_edge
    {I : Type jE} [Category.{hE} I] {F G : Iᵒᵖ ⥤ Cat.{vE,uE}}
    (α : F ⟶ G) {i l : I} (f : i ⟶ l)
    (A Z : F.obj (op i)) (B : F.obj (op l))
    (e : Z = (F.map f.op).toFunctor.obj B) (m : A ⟶ Z)
    (native : (α.app (op i)).toFunctor.obj A ⟶ (α.app (op i)).toFunctor.obj Z)
    (readout : (α.app (op i)).toFunctor.map m = native)
    (endpoint : (α.app (op i)).toFunctor.obj Z =
      (G.map f.op).toFunctor.obj ((α.app (op l)).toFunctor.obj B)) :
    (Pseudofunctor.CoGrothendieck.map (ordinaryChange α)).map
        (⟨f, m ≫ eqToHom e⟩ : (⟨i,A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨l,B⟩) =
      (⟨f, native ≫ eqToHom endpoint⟩ :
        (⟨i,(α.app (op i)).toFunctor.obj A⟩ : TotalCategory G.toPseudoFunctor') ⟶
          ⟨l,(α.app (op l)).toFunctor.obj B⟩) := by
  have states :
      (α.app (op i)).toFunctor.map (m ≫ eqToHom e) ≫
          eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality f.op)) B) =
        native ≫ eqToHom endpoint := by
    simp only [Functor.map_comp, eqToHom_map, readout, Category.assoc, eqToHom_trans]
  refine (ordinaryMap_as_edge α
    (⟨f, m ≫ eqToHom e⟩ : (⟨i,A⟩ : TotalCategory F.toPseudoFunctor') ⟶ ⟨l,B⟩)).trans ?_
  exact congrArg
    (fun state : (α.app (op i)).toFunctor.obj A ⟶
        (G.map f.op).toFunctor.obj ((α.app (op l)).toFunctor.obj B) =>
      (⟨f,state⟩ :
        (⟨i,(α.app (op i)).toFunctor.obj A⟩ : TotalCategory G.toPseudoFunctor') ⟶
          ⟨l,(α.app (op l)).toFunctor.obj B⟩)) states


end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory
universe uHC vHC uHD vHD uHE vHE uHB vHB
section
variable {C : Type uHC} [Category.{vHC} C]
    {D : Type uHD} [Category.{vHD} D]
    {E : Type uHE} [Category.{vHE} E]
    {B : Type uHB} [Category.{vHB} B]
    (F : C ⥤ D) (G : D ⥤ E) (V : C ⥤ B) (W : B ⥤ E)
    (objects : ∀ X, G.obj (F.obj X) = W.obj (V.obj X))
    (maps : ∀ (X Y : C) (H : X ⟶ Y), HEq (G.map (F.map H)) (W.map (V.map H)))

/-- The same object and whole-map readouts generate a natural comparison with
identity-transport components, before instantiating any native model category. -/
private def compIsoOfReadouts : F ⋙ G ≅ V ⋙ W :=
  NatIso.ofComponents (fun X => eqToIso (objects X)) (by
    intro X Y H
    change G.map (F.map H) ≫ eqToHom (objects Y) =
      eqToHom (objects X) ≫ W.map (V.map H)
    refine (comp_eqToHom_iff (objects Y) _ _).2 ?_
    simpa only [Category.assoc] using
      (conj_eqToHom_iff_heq (G.map (F.map H)) (W.map (V.map H))
        (objects X) (objects Y)).2 (maps X Y H))

/-- The forward comparison retains exactly the original object equality. -/
private theorem compIsoOfReadouts_hom_app (X : C) :
    (compIsoOfReadouts F G V W objects maps).hom.app X = eqToHom (objects X) := rfl

/-- The inverse comparison is the reverse of that same original equality. -/
private theorem compIsoOfReadouts_inv_app (X : C) :
    (compIsoOfReadouts F G V W objects maps).inv.app X = eqToHom (objects X).symm := rfl
end

end SHIGURE.SemanticChanges.NativeFixedReduct


namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The original raw theory functor has the exact written representative at each original arrow. -/
theorem original_rep_eq :
    ∀ {i l : J} (f : i ⟶ l), (A.rep f).arrow = A.theoryFunctor.map f := by
  intro i l f
  rfl

/-- The original raw shared comparison generates the actual whole fixed pullback before restricting any context. -/
private def fullFixedPullback {i l : J} (f : i ⟶ l) :
    FixedModels (names l) R data ⥤ FixedModels (names i) R data :=
  NativeFixedReduct.transport (fixedReduct (names l) R) (fixedReduct (names i) R)
    (modelPullback (A.rep f) R) (𝟭 _)
    (congrArg Cat.Hom.toFunctor
      ((fixedReductTransformation A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
        (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R).naturality f.op)).symm data

/-- The full fixed pullback retains exactly the original native action on every independent model and H. -/
private theorem full_fixed_pullback_forget {i l : J} (f : i ⟶ l) :
    fullFixedPullback names kept R data f ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ modelPullback (A.rep f) R := rfl

/-- The existing full total reduct reads the original native H and its raw shared-triangle equality transport. -/
private theorem original_total_reduct_map
    (names : ∀ i, Subsignature K (A.presentation i).signature)
    (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
      ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
      (sharedNameInterpretation (names i) (names l)))
    (R : CommAlgCat.{u} k)
    {X Y : TotalCategory (mixedSemantics A.theoryFunctor R)} (H : X ⟶ Y) :
    ((fun {p : Prop} (_ : p) => p) (
  NativeFixedReduct.ordinary_total_reduct_map (mixedModels A.theoryFunctor R)
    (TensorStructure R K)
    (fixedReductTransformation A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R) H
    )) :=
  NativeFixedReduct.ordinary_total_reduct_map (mixedModels A.theoryFunctor R)
    (TensorStructure R K)
    (fixedReductTransformation A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R) H

/-- The original full-total identity condition generates its actual native fixed state map before context restriction. -/
private def originalFixedState
    {X Y : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R data} (H : X ⟶ Y) :
    (Functor.Fiber.mk
      (p := fixedReduct (P := A.presentation X.val.base) (names X.val.base) R)
      (a := X.val.fiber) X.property) ⟶
      (fullFixedPullback names kept R data H.val.base).obj
        (Functor.Fiber.mk
          (p := fixedReduct (P := A.presentation Y.val.base) (names Y.val.base) R)
          (a := Y.val.fiber) Y.property) :=
  NativeFixedReduct.ordinaryFixedTotalState
    (mixedModels A.theoryFunctor R) (TensorStructure R K)
    (fixedReductTransformation A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R) data H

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
def nativeTotalRestriction : TotalCategory (mixedSemantics A.theoryFunctor R) ⥤
    TotalCategory (chosenModels ident U R).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map
    (NativeFixedReduct.ordinaryChange (nativeRestriction ident U R))

/-- Pointwise restriction keeps the actual shared preimage while retaining every original whole fixed model and H. -/
private def restrictAt (i : J) : FixedModels (P := A.presentation i) (names i) R data ⥤ Models ident U names R data i :=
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
  have left_readout :
      (fullFixedPullback names kept R data f ⋙ restrictAt ident U names R data i) ⋙
          Functor.Fiber.fiberInclusion =
        Functor.Fiber.fiberInclusion ⋙
          (modelPullback (A.rep f) R ⋙ modelPullback (U.val i).inclusion R) :=
    (Functor.assoc _ _ _).trans
      ((congrArg (fun F => fullFixedPullback names kept R data f ⋙ F)
        (restrict_at_forget ident U names R data i)).trans
        ((Functor.assoc _ _ _).symm.trans
          ((congrArg (fun F => F ⋙ modelPullback (U.val i).inclusion R)
            (full_fixed_pullback_forget names kept R data f)).trans
            (Functor.assoc _ _ _))))
  have right_readout :
      (restrictAt ident U names R data l ⋙ pullback ident U names kept trees R data f) ⋙
          Functor.Fiber.fiberInclusion =
        Functor.Fiber.fiberInclusion ⋙
          (modelPullback (U.val l).inclusion R ⋙ modelPullback
            (restrictedInterpretation (A.rep f) (U.val i) (U.val l)
              (U.property.1.representative f)) R) :=
    (Functor.assoc _ _ _).trans
      ((congrArg (fun F => restrictAt ident U names R data l ⋙ F)
        (pullback_forget ident U names kept trees R data f)).trans
        ((Functor.assoc _ _ _).symm.trans
          ((congrArg (fun F => F ⋙ modelPullback
            (restrictedInterpretation (A.rep f) (U.val i) (U.val l)
              (U.property.1.representative f)) R)
            (restrict_at_forget ident U names R data l)).trans
            (Functor.assoc _ _ _))))
  exact left_readout.trans
    ((congrArg (fun F => Functor.Fiber.fiberInclusion ⋙ F)
      (congrArg Cat.Hom.toFunctor ((nativeRestriction ident U R).naturality f.op))).trans
      right_readout.symm)

/-- Every original full fixed model is restricted to its actual independent retained fixed target object. -/
def restrictedObject
    (X : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R data) :
    Total ident U names kept (@trees) R data :=
  let native := (nativeTotalRestriction ident U R).obj X.val
  let retained := (restrictAt ident U names R data X.val.base).obj
    (Functor.Fiber.mk
      (p := fixedReduct (P := A.presentation X.val.base) (names X.val.base) R)
      (a := X.val.fiber) X.property)
  { base := native.base
    fiber := Functor.Fiber.mk
      (p := fixedReduct (P := (U.val native.base).selected)
        (RetainedPointwise.retainedNames
          (K := sharedPrimitiveTheory (names native.base))
          (P := A.presentation native.base) (names native.base) (U.val native.base)) R)
      (a := native.fiber) retained.property }

/-- The original native H is mapped into the actual independent retained fixed total category using the raw-derived context square. -/
private def restrictedMap
    {X Y : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data} (H : X ⟶ Y) :
    restrictedObject ident U names (@kept) (@trees) R data X ⟶ restrictedObject ident U names (@kept) (@trees) R data Y :=
  ⟨H.val.base, (restrictAt ident U names R data X.val.base).map (originalFixedState names (@kept) R data H) ≫
    eqToHom (Functor.congr_obj (fixed_restriction_square ident U names (@kept) (@trees) R data H.val.base)
      (⟨Y.val.fiber,Y.property⟩ : FixedModels (names Y.val.base) R data))⟩

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained



namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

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
  cases states
  rfl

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
    (forgetTransformation ident U names kept trees R data) (by
      intro i
      change (Functor.Fiber.fiberInclusion : Models ident U names R data i.unop ⥤ _).Faithful
      infer_instance)

/-- The original restricted object forgets to exactly its whole native context
restriction; neither its original index nor its independent model is replaced. -/
private theorem forget_restrictedObject
    (X : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R data) :
    (forgetTotal ident U names kept trees R data).obj
        (restrictedObject ident U names kept trees R data X) =
      (nativeTotalRestriction ident U R).obj X.val := rfl

/-- The raw-derived fixed restriction sends every original H to the same whole
native total arrow. Equality transports come only from the original context square. -/
private theorem forget_restrictedMap
    {X Y : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) kept R data}
    (H : X ⟶ Y) :
    (forgetTotal ident U names kept trees R data).map
        (restrictedMap ident U names kept trees R data H) =
      (nativeTotalRestriction ident U R).map H.val := by
  let source : FixedModels (P := A.presentation X.val.base) (names X.val.base) R data :=
    Functor.Fiber.mk (p := fixedReduct (P := A.presentation X.val.base) (names X.val.base) R)
      (a := X.val.fiber) X.property
  let target : FixedModels (P := A.presentation Y.val.base) (names Y.val.base) R data :=
    Functor.Fiber.mk (p := fixedReduct (P := A.presentation Y.val.base) (names Y.val.base) R)
      (a := Y.val.fiber) Y.property
  have raw :
      (Functor.Fiber.fiberInclusion : Models ident U names R data X.val.base ⥤ _).map
          ((restrictAt ident U names R data X.val.base).map (originalFixedState names kept R data H)) =
        (modelPullback (U.val X.val.base).inclusion R).map H.val.fiber := rfl
  have left := NativeFixedReduct.ordinaryMap_transported_edge
    (forgetTransformation ident U names kept trees R data) H.val.base
    ((restrictAt ident U names R data X.val.base).obj source)
    ((restrictAt ident U names R data X.val.base).obj
      ((fullFixedPullback names kept R data H.val.base).obj target))
    ((restrictAt ident U names R data Y.val.base).obj target)
    (Functor.congr_obj
      (fixed_restriction_square ident U names kept trees R data H.val.base) target)
    ((restrictAt ident U names R data X.val.base).map (originalFixedState names kept R data H))
    ((modelPullback (U.val X.val.base).inclusion R).map H.val.fiber) raw
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((nativeRestriction ident U R).naturality H.val.base.op)) Y.val.fiber)
  have right := NativeFixedReduct.ordinaryMap_as_edge (nativeRestriction ident U R) H.val
  exact left.trans right.symm

/-- Every original full fixed model and original fixed total H enters the full
independent retained fixed total category. The native functor laws are reflected
through the faithful target forgetting functor. -/
def contextRestriction :
    FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data ⥤
      Total ident U names (@kept) (@trees) R data where
  obj X := restrictedObject ident U names (@kept) (@trees) R data X
  map H := restrictedMap ident U names (@kept) (@trees) R data H
  map_id X := by
    letI := forgetTotal_faithful ident U names (@kept) (@trees) R data
    apply (forgetTotal ident U names (@kept) (@trees) R data).map_injective
    exact (forget_restrictedMap ident U names (@kept) (@trees) R data (𝟙 X)).trans
      (((nativeTotalRestriction ident U R).map_id X.val).trans
        ((forgetTotal ident U names (@kept) (@trees) R data).map_id
          (restrictedObject ident U names (@kept) (@trees) R data X)).symm)
  map_comp H K := by
    letI := forgetTotal_faithful ident U names (@kept) (@trees) R data
    apply (forgetTotal ident U names (@kept) (@trees) R data).map_injective
    calc
      _ = (nativeTotalRestriction ident U R).map (H.val ≫ K.val) :=
        forget_restrictedMap ident U names (@kept) (@trees) R data (H ≫ K)
      _ = (nativeTotalRestriction ident U R).map H.val ≫
          (nativeTotalRestriction ident U R).map K.val :=
        (nativeTotalRestriction ident U R).map_comp H.val K.val
      _ = (forgetTotal ident U names (@kept) (@trees) R data).map
            (restrictedMap ident U names (@kept) (@trees) R data H) ≫
          (forgetTotal ident U names (@kept) (@trees) R data).map
            (restrictedMap ident U names (@kept) (@trees) R data K) :=
        congrArg₂ (fun f g => f ≫ g)
          (forget_restrictedMap ident U names (@kept) (@trees) R data H).symm
          (forget_restrictedMap ident U names (@kept) (@trees) R data K).symm
      _ = _ := ((forgetTotal ident U names (@kept) (@trees) R data).map_comp
        (restrictedMap ident U names (@kept) (@trees) R data H)
        (restrictedMap ident U names (@kept) (@trees) R data K)).symm

/-- The original restricted object has exactly the whole native total readback. -/
theorem contextRestriction_obj
    (X : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data) :
    (forgetTotal ident U names (@kept) (@trees) R data).obj
        ((contextRestriction ident U names (@kept) (@trees) R data).obj X) =
      (nativeTotalRestriction ident U R).obj X.val := rfl

/-- Every original H has exactly the original whole native restriction readback. -/
theorem contextRestriction_map
    {X Y : FixedTotal A.theoryFunctor names (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A) (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data}
    (H : X ⟶ Y) :
    (forgetTotal ident U names (@kept) (@trees) R data).map
        ((contextRestriction ident U names (@kept) (@trees) R data).map H) =
      (nativeTotalRestriction ident U R).map H.val :=
  forget_restrictedMap ident U names (@kept) (@trees) R data H

universe uDI vDI

/-- A homogeneous equality of two arrows implies its identity square before
instantiating any native total category, functor record, or context model. -/
theorem directIdentitySquareOfEq
    {C : Type uDI} [Category.{vDI} C] {P Q : C} {left right : P ⟶ Q}
    (same : left = right) : left ≫ 𝟙 Q = 𝟙 P ≫ right :=
  (CategoryTheory.Category.comp_id left).trans
    (same.trans (CategoryTheory.Category.id_comp right).symm)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
