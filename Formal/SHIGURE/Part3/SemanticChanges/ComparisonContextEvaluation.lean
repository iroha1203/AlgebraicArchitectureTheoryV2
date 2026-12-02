import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextRealizations

/-! # Functorial evaluation of written comparison restrictions

The directly restricted realizations act on all comparisons through their
readout. The unit, composition and coefficient interchange are induced by
the model-category actions at their independent endpoints.
-/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j v

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)
variable (W : D.DerivedFixedRepresentatives) {U V : D.SupportedFixedCtx W}
variable (M : Structure D.fixedSignature)

/-- The restricted mixed interpretation uses the actual reduct of its unique written realization. -/
def writtenRestrictionObject (h : U ≤ V) (x : (D.derivedFixedPrimitiveMode W V M).Object) :
    (D.derivedFixedPrimitiveMode W U M).Object :=
  let α := D.derivedFixedContextRestriction W h M
  let n := (D.writtenValuesEquiv W V M x.interpretation x.source.fiber x.target.fiber).symm x.symbols
  ⟨(Pseudofunctor.CoGrothendieck.map α).obj x.source,
   (Pseudofunctor.CoGrothendieck.map α).obj x.target, x.interpretation,
   D.writtenValues W U M _ _ _ (D.restrictWritten W M h _ _ _ n)⟩

/-- Independently restricting the written interpretation preserves the transported endpoints and symbols. -/
private theorem transport_obj_written (h : U ≤ V) (x : (D.derivedFixedPrimitiveMode W V M).Object) :
    ((D.derivedFixedPrimitiveMode W V M).transport (D.derivedFixedPrimitiveMode W U M)
      (D.derivedFixedContextRestriction W h M)).obj x = D.writtenRestrictionObject W M h x := by
  let e := D.writtenValuesEquiv W V M x.interpretation x.source.fiber x.target.fiber
  have ev : D.writtenValues W V M _ _ _ (e.symm x.symbols) = x.symbols := e.apply_symm_apply _
  rw [PrimitiveTheoryMode.transport_obj]
  apply congrArg (PrimitiveTheoryMode.Object.mk _ _ _)
  exact ((D.restrictWritten_symbols W M h _ _ _ (e.symm x.symbols)).trans
    (congrArg ((D.derivedFixedPrimitiveMode W V M).transportSymbols (D.derivedFixedPrimitiveMode W U M)
      (D.derivedFixedContextRestriction W h M) _ _ _) ev)).symm

/-- Restrict all comparison arrows, with the object action given by the primitive declarations and their Laws. -/
def writtenRestriction (h : U ≤ V) :
    (D.derivedFixedPrimitiveMode W V M).Comparisons ⥤ (D.derivedFixedPrimitiveMode W U M).Comparisons :=
  ((D.derivedFixedPrimitiveMode W V M).transport (D.derivedFixedPrimitiveMode W U M)
    (D.derivedFixedContextRestriction W h M)).copyObj (D.writtenRestrictionObject W M h)
      (fun x => eqToIso (D.transport_obj_written W M h x))

/-- Copying the object action along pointwise equalities gives the original functor. -/
private theorem copy_equal {C E : Type*} [Category* C] [Category* E]
    (F : C ⥤ E) (o : C → E) (h : ∀ x, F.obj x = o x) :
    F.copyObj o (fun x => eqToIso (h x)) = F := by
  have e := (funext h).symm
  subst o
  apply Functor.ext_of_iso (F.isoCopyObj _ (fun x => eqToIso (h x))).symm (fun _ => rfl)

/-- The comparison functors agree on every endpoint isomorphism and commuting square. -/
theorem writtenRestriction_eq (h : U ≤ V) :
    D.writtenRestriction W M h =
      (D.derivedFixedPrimitiveMode W V M).transport (D.derivedFixedPrimitiveMode W U M)
        (D.derivedFixedContextRestriction W h M) :=
  copy_equal _ _ _

/-- The readout of every directly restricted comparison is natural for moving source and target theories. -/
def writtenRestrictionReadout (h : U ≤ V) :
    D.writtenRestriction W M h ⋙ (D.derivedFixedPrimitiveMode W U M).readout ≅
      (D.derivedFixedPrimitiveMode W V M).readout ⋙
        mapChanges (Pseudofunctor.CoGrothendieck.map (D.derivedFixedContextRestriction W h M)) :=
  eqToIso (congrArg (fun R => R ⋙ (D.derivedFixedPrimitiveMode W U M).readout)
    (D.writtenRestriction_eq W M h)) ≪≫
    (D.derivedFixedPrimitiveMode W V M).transportReadout _ _

/-- On each ordinary coefficient arrow the actual context family uses the original strong restriction. -/
private theorem context_map (h : U ≤ V) :
    (D.derivedFixedContextFamily W M).map (show Opposite.op V ⟶ Opposite.op U from (homOfLE h).op).toLoc =
      D.derivedFixedContextRestriction W h M := rfl

/-- Each direct restriction is primitive transport for the original context family's coefficient arrow. -/
theorem writtenRestriction_family (h : U ≤ V) :
    D.writtenRestriction W M h =
      (D.derivedFixedPrimitiveMode W V M).transport (D.derivedFixedPrimitiveMode W U M)
        ((D.derivedFixedContextFamily W M).map (show Opposite.op V ⟶ Opposite.op U from (homOfLE h).op).toLoc) := by
  rw [D.context_map W M h]
  exact D.writtenRestriction_eq W M h

/-- Compose two evaluated functors across a middle equivalence, cancelling its recovery followed by readout. -/
private def cancelIntermediate {X Y Z K L T : Type*}
    [Category* X] [Category* Y] [Category* Z] [Category* K] [Category* L] [Category* T]
    (start : X ⥤ Y) (first : Y ⥤ Z) (e : K ≌ Z) (second : Z ⥤ L) (finish : L ⥤ T)
    (combined : Y ⥤ L) (join : first ⋙ second ≅ combined) :
    (start ⋙ first ⋙ e.inverse) ⋙ (e.functor ⋙ second ⋙ finish) ≅ start ⋙ combined ⋙ finish := by
  let tail := second ⋙ finish
  let cut : e.inverse ⋙ e.functor ⋙ tail ≅ tail :=
    (Functor.associator e.inverse e.functor tail).symm ≪≫
      Functor.isoWhiskerRight e.counitIso tail ≪≫ Functor.leftUnitor tail
  let inner : (first ⋙ e.inverse) ⋙ (e.functor ⋙ tail) ≅ combined ⋙ finish :=
    Functor.associator first e.inverse (e.functor ⋙ tail) ≪≫ Functor.isoWhiskerLeft first cut ≪≫
      (Functor.associator first second finish).symm ≪≫ Functor.isoWhiskerRight join finish
  exact Functor.associator start (first ⋙ e.inverse) (e.functor ⋙ tail) ≪≫ Functor.isoWhiskerLeft start inner

/-- Two successive primitive transports cancel the intermediate symbol recovery and evaluation. -/
private def transportComposition {F G H : TheorySemantics J}
    (A : PrimitiveTheoryMode F) (B : PrimitiveTheoryMode G) (C : PrimitiveTheoryMode H)
    (a : F ⟶ G) (b : G ⟶ H) :
    A.transport B a ⋙ B.transport C b ≅ A.transport C (a ≫ b) :=
  cancelIntermediate A.readout (mapChanges (Pseudofunctor.CoGrothendieck.map a)) B.equivalence
    (mapChanges (Pseudofunctor.CoGrothendieck.map b)) C.inverse (mapChanges (Pseudofunctor.CoGrothendieck.map (a ≫ b)))
    ((mapChangesComp _ _).symm ≪≫ (mapChangesIso (Pseudofunctor.CoGrothendieck.mapCompIso a b)).symm)

/-- A modification of model transports induces the same modification on evaluated comparison arrows. -/
private def transportModification {F G : TheorySemantics J}
    (A : PrimitiveTheoryMode F) (B : PrimitiveTheoryMode G) {a b : F ⟶ G} (m : a ≅ b) :
    A.transport B a ≅ A.transport B b :=
  Functor.isoWhiskerLeft A.readout
    (Functor.isoWhiskerRight (mapChangesIso (CoefficientTheoryFamily.totalModification m)) B.inverse)

/-- Transport through the identity of a model category uses the actual primitive equivalence unit. -/
private def transportIdentity {F : TheorySemantics J} (A : PrimitiveTheoryMode F) :
    A.transport A (𝟙 F) ≅ 𝟭 A.Comparisons :=
  let trivial := mapChangesIso (Pseudofunctor.CoGrothendieck.mapIdIso F) ≪≫ mapChangesId _
  Functor.isoWhiskerLeft A.readout (Functor.isoWhiskerRight trivial A.inverse ≪≫ Functor.leftUnitor A.inverse) ≪≫
    A.equivalence.unitIso.symm

/-- The direct restriction at the identity uses the original unit modification of the selected model categories. -/
def writtenRestrictionUnit (X : D.SupportedFixedCtx W) :
    D.writtenRestriction W M (le_refl X) ≅ 𝟭 (D.derivedFixedPrimitiveMode W X M).Comparisons :=
  let A := D.derivedFixedPrimitiveMode W X M
  eqToIso (D.writtenRestriction_eq W M (le_refl X)) ≪≫ transportModification A A (D.derived_context_unit W M X) ≪≫
    transportIdentity A

/-- The direct restriction along two inclusions uses the original compositor of the supported model family. -/
def writtenRestrictionComposition {T : D.SupportedFixedCtx W} (h : U ≤ V) (k : V ≤ T) :
    D.writtenRestriction W M (h.trans k) ≅ D.writtenRestriction W M k ⋙ D.writtenRestriction W M h :=
  let A := D.derivedFixedPrimitiveMode W T M
  let B := D.derivedFixedPrimitiveMode W V M
  let C := D.derivedFixedPrimitiveMode W U M
  eqToIso (D.writtenRestriction_eq W M (h.trans k)) ≪≫
    transportModification A C (D.derived_context_composition W M h k) ≪≫
    (transportComposition A B C (D.derivedFixedContextRestriction W k M) (D.derivedFixedContextRestriction W h M)).symm ≪≫
    eqToIso (congrArg₂ (fun L R => L ⋙ R) (D.writtenRestriction_eq W M k).symm (D.writtenRestriction_eq W M h).symm)

/-- Independent coefficient changes commute with the written restriction through the given interchange
modification on the endpoint model categories. The induced square is natural on all comparison arrows. -/
def writtenCoefficientInterchange (h : U ≤ V) (M' : Structure D.fixedSignature)
    (large : D.derivedFixedSemantics W V M ⟶ D.derivedFixedSemantics W V M')
    (small : D.derivedFixedSemantics W U M ⟶ D.derivedFixedSemantics W U M')
    (χ : D.derivedFixedContextRestriction W h M ≫ small ≅ large ≫ D.derivedFixedContextRestriction W h M') :
    D.writtenRestriction W M h ⋙ (D.derivedFixedPrimitiveMode W U M).transport (D.derivedFixedPrimitiveMode W U M') small ≅
      (D.derivedFixedPrimitiveMode W V M).transport (D.derivedFixedPrimitiveMode W V M') large ⋙ D.writtenRestriction W M' h := by
  let A := D.derivedFixedPrimitiveMode W V M
  let B := D.derivedFixedPrimitiveMode W U M
  let C := D.derivedFixedPrimitiveMode W V M'
  let E := D.derivedFixedPrimitiveMode W U M'
  exact Functor.isoWhiskerRight (eqToIso (D.writtenRestriction_eq W M h)) (B.transport E small) ≪≫
    transportComposition A B E (D.derivedFixedContextRestriction W h M) small ≪≫ transportModification A E χ ≪≫
    (transportComposition A C E large (D.derivedFixedContextRestriction W h M')).symm ≪≫ Functor.isoWhiskerLeft (A.transport C large) (eqToIso (D.writtenRestriction_eq W M' h).symm)

end SHIGURE.SemanticChanges.TheoryPresentationData
