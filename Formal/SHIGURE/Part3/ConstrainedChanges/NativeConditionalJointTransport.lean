import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransportCore

/-! # Actual Set conditional joint transport

This downstream leaf retains the same original Set record producer, arbitrary
selector witnesses, strict transport and whole coefficient/context interchange.
The generic conditional transport is imported without changing its data.
-/

universe c₀ c₁ c₂ c₃ c₄ c₅ h₀ h₁ h₂ h₃ h₄ h₅
universe c hc b hb j hj d hd u x
universe sv hv su hu
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Reuse the domain of the next existing primitive input as a type annotation, preserving its exact original declaration and universe data. -/
private abbrev originalArgumentType {A : Sort c₄} {B : A → Sort c₅}
    (_f : (a : A) → B a) : Sort c₄ := A

section ActualOriginalSetDriver
variable {K₀ : Type d} [Category.{hd} K₀]

/-- Apply the same actual source17 factory to its original primitive/coherence prefix once, retaining its literal remaining input types. -/
private def setOriginalRecordAfterCoherence (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K₀)
    (L : Type b) [Category.{hb} L] {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (DV : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) (DU : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U))))
    (parameters : ∀ a, DV.decoration a ⟶ ((comparisonOnChanges (setContextJointComparison D L inside)).app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters witness)
    (coherentV : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) DV) (coherentU : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U)))) DU)
 :=
  @setAdmittedJointComparison.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU

/-- The actual Set native rows and the source17 generated original records supply every input of the endpoint/conditional/strict construction. -/
def setOriginalConditionalStrictTransport (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K₀)
    (L : Type b) [Category.{hb} L] {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (DV : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) (DU : ParameterData.{max (max hd u) d (u+1),max hd u,j,hj,b,hb} (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U))))
    (parameters : ∀ a, DV.decoration a ⟶ ((comparisonOnChanges (setContextJointComparison D L inside)).app a).op.toPseudoFunctor.comp (DU.decoration a))
    (witness : OriginalContextWitness (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters)
    (fiberNatural : OriginalContextFiberNatural (comparisonOnChanges (setContextJointComparison D L inside)) DV DU parameters witness)
    (coherentV : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) DV) (coherentU : ParameterCoherence (G := (changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U)))) DU)
    (unitFiber : originalArgumentType (setOriginalRecordAfterCoherence (D := D) (L := L) (inside := inside) (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU)))
    (compositionFiber : originalArgumentType (setOriginalRecordAfterCoherence (D := D) (L := L) (inside := inside) (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU) unitFiber))
    (extraV : ∀ a, Records (DV.decoration a) → Prop)
    (extraU : ∀ a, Records (DU.decoration a) → Prop)
    (keepV : ∀ {a a' : L} (f : a ⟶ a') x, extraV a x → extraV a' ((recordMap ((changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V))).map f.toLoc).toFunctor (DV.decoration a) (DV.decoration a') (DV.map f)).obj x))
    (keepU : ∀ {a a' : L} (f : a ⟶ a') x, extraU a x → extraU a' ((recordMap ((changeFamily (totalCoefficientFamily (D.setContextCoefficientFamily L U))).map f.toLoc).toFunctor (DU.decoration a) (DU.decoration a') (DU.map f)).obj x))
    (keepContext : ∀ a x, extraV a x → extraU a ((recordMap ((comparisonOnChanges (setContextJointComparison D L inside)).app a) (DV.decoration a) (DU.decoration a) (parameters a)).obj x))
    (side : EndpointChoice)
    (fixed : FamilyComparison (terminalGroupoidFamily (B := L))
      (modelComparisonFamily (totalCoefficientFamily (D.setContextCoefficientFamily L V)))) :=
  let native := setContextJointComparison D L inside
  let records := setOriginalRecordAfterCoherence (D := D) (L := L) (inside := inside) (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU) unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext
  originalConditionalStrictTransport (native := native)
    (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness) (fiberNatural := @fiberNatural)
    (coherentV := coherentV) (coherentU := coherentU) (extraV := extraV) (extraU := extraU)
    (keepV := @keepV) (keepU := @keepU) (keepContext := keepContext) (K := records)
    (appLaw := fun a => @setAdmittedJointComparison_app.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a)
    (gammaLaw := fun {a b} f x => heq_of_eq (@setAdmittedJointComparison_comparison.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a b f x))
    (readoutLaw := fun a => @setAdmittedJointComparison_readout.{d,hd,b,hb,u,x,j,hj} K₀ (inferInstance : Category.{hd} K₀) D L (inferInstance : Category.{hb} L) U V inside DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber extraV extraU @keepV @keepU keepContext a)
    (side := side) (fixed := fixed)
end ActualOriginalSetDriver

section JointConstantNativeComparison
variable {I : Type d} [Category.{hd} I]
  {F G : TheorySemantics.{d,hd,c,hc} I}

/-- The original total lift sends a modification through the actual model-fiber inclusion on each complete total object. -/
private theorem totalJointModification_app {α β : F ⟶ G} (m : α ⟶ β)
    (x : TotalCategory F) :
    ((totalHomMap F G).map m).app x =
      (CoGrothendieck.ι G x.base).map ((m.as.app ⟨Opposite.op x.base⟩).toNatTrans.app x.fiber) := rfl

/-- The inverse of the canonical native constant-context cell is exactly the original coefficient-first unit pasting. -/
private theorem jointConstantNativeComparison_reverse (t : F ⟶ G) :
    (totalSquare t (𝟙 G) (𝟙 F) t (constantContextNativeCell t)).symm =
      Functor.isoWhiskerRight (CoGrothendieck.mapIdIso F) (CoGrothendieck.map t) ≪≫
        Functor.leftUnitor (CoGrothendieck.map t) ≪≫
        (Functor.rightUnitor (CoGrothendieck.map t)).symm ≪≫
        Functor.isoWhiskerLeft (CoGrothendieck.map t) (CoGrothendieck.mapIdIso G).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp [totalSquare, constantContextNativeCell, totalJointModification_app,
    CoGrothendieck.mapCompIso, CoGrothendieck.mapIdIso,
    Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
    Functor.comp_obj, Functor.id_obj]
  let image : TotalCategory G := (CoGrothendieck.ι G x.base).obj
    ((t.app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber)
  change (𝟙 image ≫ 𝟙 image ≫ 𝟙 image : image ⟶ image) = 𝟙 image
  exact (@Category.id_comp (TotalCategory G) (Cat.str (Cat.of (TotalCategory G)))
    image image (𝟙 image ≫ 𝟙 image)).trans
      (@Category.id_comp (TotalCategory G) (Cat.str (Cat.of (TotalCategory G)))
        image image (𝟙 image))

end JointConstantNativeComparison


section JointCanonicalUnitPasting
variable {A : Type c₀} [Category.{h₀} A] {C : Type c₁} [Category.{h₁} C]
  (F : A ⥤ A) (G : C ⥤ C) (η : F ≅ 𝟭 A) (ε : G ≅ 𝟭 C)

/-- The coefficient-first constant-context word uses the same native unit comparisons at both ends. -/
private def canonicalUnitPasting (H : A ⥤ C) : F ⋙ H ≅ H ⋙ G :=
  Functor.isoWhiskerRight η H ≪≫ Functor.leftUnitor H ≪≫
    (Functor.rightUnitor H).symm ≪≫ Functor.isoWhiskerLeft H ε.symm

/-- Retagging a whole context functor preserves the entire canonical unit word. -/
private theorem canonicalUnitPasting_transport {H H' : A ⥤ C} (same : H = H') :
    eqToIso (congrArg (fun K => F ⋙ K) same) ≪≫ canonicalUnitPasting F G η ε H' ≪≫
      (eqToIso (congrArg (fun K => K ⋙ G) same)).symm = canonicalUnitPasting F G η ε H := by
  cases same
  simp
end JointCanonicalUnitPasting

section ActualSetOriginalChi
variable {K : Type d} [Category.{hd} K]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
  {L : Type b} [Category.{hb} L] {U V : D.ClosedContextFamily}

/-- The existing whole native context readout identifies the same original Set context map, without replacing its state action. -/
private theorem setJointContextFunctor_eq (inside : U ≤ V) :
    CoGrothendieck.map (setNativeContext D inside) = D.contextModelRestriction inside :=
  eq_of_heq (setContextTotalMap D inside)

/-- Transport only the endpoints of the old Set chi along its proven whole native context equality. -/
def setOriginalContextChi (inside : U ≤ V) {a b : L} (f : a ⟶ b) :=
  let same := setJointContextFunctor_eq D inside
  eqToIso (congrArg (fun H => CoGrothendieck.map (𝟙 (D.models V).toPseudoFunctor') ⋙ H) same) ≪≫
    setContextScalarChi D inside f ≪≫
    (eqToIso (congrArg (fun H => H ⋙ CoGrothendieck.map (𝟙 (D.models U).toPseudoFunctor')) same)).symm

/-- The old coefficient-first Set chi is the inverse of the same new native context-first cell, as a whole natural isomorphism. -/
theorem setOriginalContextChi_eq_generated (inside : U ≤ V) {a b : L} (f : a ⟶ b) :
    setOriginalContextChi D inside f =
      (totalSquare (setNativeContext D inside) (𝟙 (D.models U).toPseudoFunctor')
        (𝟙 (D.models V).toPseudoFunctor') (setNativeContext D inside)
        (constantContextNativeCell (setNativeContext D inside))).symm := by
  have old := canonicalUnitPasting_transport
    (CoGrothendieck.map (𝟙 (D.models V).toPseudoFunctor'))
    (CoGrothendieck.map (𝟙 (D.models U).toPseudoFunctor'))
    (CoGrothendieck.mapIdIso _) (CoGrothendieck.mapIdIso _)
    (setJointContextFunctor_eq D inside)
  exact old.trans (jointConstantNativeComparison_reverse (setNativeContext D inside)).symm
end ActualSetOriginalChi

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
