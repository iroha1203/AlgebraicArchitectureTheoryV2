import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramJointCellCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramJointPullbackNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.BasedDiagramCompletionPoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramFamilyIntegration
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalJointTransportCore

/-! # Naturality of tested primitive diagram records -/

universe r hr j hj k hk a ha b hb c hc w hw q hq
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section CanonicalTestedPrimitiveRecords
variable {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  {B : Type c} [Category.{hc} B]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]

/-- Construct the original primitive records over the exact tested total
family tests.comp(totalCoefficientFamily family). Each fiber equivalence is
D2's existing original reader at tests.obj S, never an external input. -/
def nativeTestedPrimitiveDiagramRecordFamily :=
  equivalentFiberFamily
    (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk (tests.obj S)))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (tests.obj S))))

/-- Read the same original H and every comparison into the canonical tested
semantic family, retaining its original coefficient unit and composition. -/
def nativeTestedPrimitiveDiagramRecordEvaluation :
    FamilyComparison (nativeTestedPrimitiveDiagramRecordFamily family tests J)
      (diagramGroupoidFamily
        (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J) :=
  equivalentFiberEvaluation
    (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk (tests.obj S)))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (tests.obj S))))

/-- Restore the exact original primitive components through the same D2
reader, with no independently supplied completion or comparison family. -/
def nativeTestedPrimitiveDiagramRecordRestoration :
    FamilyComparison
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
      (nativeTestedPrimitiveDiagramRecordFamily family tests J) :=
  equivalentFiberRestoration
    (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J)
    (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (family.obj (.mk (tests.obj S)))))
    (fun S => primitiveDiagramRecordEquivalence (J := J) (family.obj (.mk (tests.obj S))))

end CanonicalTestedPrimitiveRecords

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section TestedOriginalContext
variable {B : Type r} [Category.{hr} B]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))

/-- The same canonical native comparison acts on the original primitive
records by evaluating, applying it to every original vertex/edge, and restoring. -/
def originalTestedPrimitiveContext :
    FamilyComparison (nativeTestedPrimitiveDiagramRecordFamily familyV tests J)
      (nativeTestedPrimitiveDiagramRecordFamily familyU tests J) :=
  ((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).comp
    (diagramFamilyComparison J native)).comp
      (nativeTestedPrimitiveDiagramRecordRestoration familyU tests J)

/-- The actual original reader counit gives the whole canonical diagram
readout square for the same native transport. -/
def originalTestedPrimitiveContextSquare (S : B) :
    (originalTestedPrimitiveContext familyV familyU tests J native).app S ⋙
        (nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J).app S ≅
      (nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).app S ⋙
        (diagramFamilyComparison J native).app S :=
  Functor.isoWhiskerLeft
    ((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).app S ⋙
      (diagramFamilyComparison J native).app S)
    (primitiveDiagramRecordEquivalence (J := J)
      (familyU.obj (.mk (tests.obj S)))).counitIso ≪≫
    Functor.rightUnitor _

/-- Coefficient naturality of that same square follows from the original
reader counit naturality, before any concrete model family is substituted. -/
theorem originalTestedPrimitiveContextSquare_naturality
    {S T : B} (f : S ⟶ T)
    (x : (nativeTestedPrimitiveDiagramRecordFamily familyV tests J).obj (.mk S)) :
    (((originalTestedPrimitiveContext familyV familyU tests J native).comp
      (nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J)).naturality f).hom.app x ≫
        ((diagramGroupoidFamily
          (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).map f.toLoc).toFunctor.map
          ((originalTestedPrimitiveContextSquare familyV familyU tests J native S).hom.app x) =
      (originalTestedPrimitiveContextSquare familyV familyU tests J native T).hom.app
        (((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor.obj x) ≫
        (((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).comp
          (diagramFamilyComparison J native)).naturality f).hom.app x := by
  have original := originalDiagramCell_whiskerLeft
    ((nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J).comp
      (diagramFamilyComparison J native))
    ((nativeTestedPrimitiveDiagramRecordRestoration familyU tests J).comp
      (nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J))
    (FamilyComparison.identity
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J))
    (fun S => (primitiveDiagramRecordEquivalence (J := J)
      (familyU.obj (.mk (tests.obj S)))).counitIso)
    (fun {_ _} f x => originalDiagramReaderCounit_naturality
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J)
      (fun S => Cat.of (PrimitiveDiagramRecords (J := J) (familyU.obj (.mk (tests.obj S)))))
      (fun S => primitiveDiagramRecordEquivalence (J := J) (familyU.obj (.mk (tests.obj S)))) f x)
    f x
  simpa only [originalTestedPrimitiveContext, originalTestedPrimitiveContextSquare,
    nativeTestedPrimitiveDiagramRecordEvaluation, nativeTestedPrimitiveDiagramRecordRestoration,
    FamilyComparison.comp, FamilyComparison.identity, Iso.trans_hom, Iso.app_hom,
    NatTrans.comp_app, Functor.mapIso_hom, NatIso.ofComponents_hom_app,
    Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.id_map, Functor.map_comp,
    @CategoryTheory.Functor.map_id
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk S))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk S)))
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T)))
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).map f.toLoc).toFunctor,
    @CategoryTheory.Category.id_comp
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))),
    @CategoryTheory.Category.comp_id
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))
      (Cat.str ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J).obj (.mk T))),
    Category.assoc] using original

end TestedOriginalContext

section AbstractTriangle
variable {B : Type b} [Category.{hb} B]
  {M N : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}}
  (H : FamilyComparison M N)

/-- The native composition law with its original coefficient triangle,
proved with arrows and model categories still abstract. -/
private theorem originalPointTriangle {a b d : B} (f : a ⟶ b) (g : b ⟶ d)
    (h : a ⟶ d) (same : f ≫ g = h) (x : M.obj (.mk a)) :
    (H.app d).map ((Cat.Hom.toNatIso
      (M.mapComp' f.toLoc g.toLoc h.toLoc
        (congrArg (fun k : a ⟶ d => k.toLoc) same))).hom.app x) ≫
      (H.naturality g).hom.app ((M.map f.toLoc).toFunctor.obj x) ≫
      (N.map g.toLoc).toFunctor.map ((H.naturality f).hom.app x) =
    (H.naturality h).hom.app x ≫
      (Cat.Hom.toNatIso (N.mapComp' f.toLoc g.toLoc h.toLoc
        (congrArg (fun k : a ⟶ d => k.toLoc) same))).hom.app ((H.app a).obj x) := by
  subst h
  change (H.app d).map ((Cat.Hom.toNatIso
      (M.mapComp' f.toLoc g.toLoc (f.toLoc ≫ g.toLoc) rfl)).hom.app x) ≫
      (H.naturality g).hom.app ((M.map f.toLoc).toFunctor.obj x) ≫
      (N.map g.toLoc).toFunctor.map ((H.naturality f).hom.app x) =
    (H.naturality (f ≫ g)).hom.app x ≫
      (Cat.Hom.toNatIso (N.mapComp' f.toLoc g.toLoc (f.toLoc ≫ g.toLoc) rfl)).hom.app
        ((H.app a).obj x)
  rw [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
    CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]
  exact (H.composition f g x).symm

end AbstractTriangle

section ActualCoefficientPoint
variable {R : Type r} [CommRing R]
  {M N : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{hc,c}}
  (H : FamilyComparison M N) (a : M.obj (.mk (CommAlgCat.of R R)))

/-- The one original fixed realization is transported by the original
native cell, rather than an externally supplied finished point comparison. -/
def originalFixedPointNativeSquare (S : CommAlgCat.{r} R) :
    (coefficientRealizationPoint M a).app S ⋙ H.app S ≅
      (coefficientRealizationPoint N ((H.app (CommAlgCat.of R R)).obj a)).app S :=
  NatIso.ofComponents (fun _ => (H.naturality (coefficientStructureMap S)).app a) (by
    intro X Y f
    change (H.app S).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [(H.app S).map_id, Category.id_comp, Category.comp_id])

/-- This fixed-point square retains the same original native coefficient
composition; no completed modification equation is a material input. -/
theorem originalFixedPointNativeSquare_naturality
    {S T : CommAlgCat.{r} R} (f : S ⟶ T) :
    (H.app T).map
        (((coefficientRealizationPoint M a).naturality f).hom.app (Discrete.mk PUnit.unit)) ≫
      (H.naturality f).hom.app
        (((coefficientRealizationPoint M a).app S).obj (Discrete.mk PUnit.unit)) ≫
      (N.map f.toLoc).toFunctor.map ((originalFixedPointNativeSquare H a S).hom.app
        (Discrete.mk PUnit.unit)) =
    (originalFixedPointNativeSquare H a T).hom.app (Discrete.mk PUnit.unit) ≫
      ((coefficientRealizationPoint N
        ((H.app (CommAlgCat.of R R)).obj a)).naturality f).hom.app
        (Discrete.mk PUnit.unit) := by
  simpa only [coefficientRealizationPoint, coefficientRealizationComparison,
    originalFixedPointNativeSquare, NatIso.ofComponents_hom_app, Functor.const,
    Functor.comp_obj] using
    originalPointTriangle H (coefficientStructureMap S) f (coefficientStructureMap T)
      (coefficientStructureMap_comp f) a

end ActualCoefficientPoint

section BasedCompletionPoint
variable {B : Type r} [Category.{hr} B]
  (anchor : CompletionCoefficientAnchor B)
  {M N : Pseudofunctor (LocallyDiscrete (B)) Cat.{hc,c}}
  (H : FamilyComparison M N) (a : M.obj (.mk anchor.base))

/-- The one original fixed realization is transported by the original
native cell, rather than an externally supplied finished point comparison. -/
def basedFixedPointNativeSquare (S : B) :
    (basedCompletionRealizationPoint anchor M a).app S ⋙ H.app S ≅
      (basedCompletionRealizationPoint anchor N ((H.app anchor.base).obj a)).app S :=
  NatIso.ofComponents (fun _ => (H.naturality (anchor.arrow S)).app a) (by
    intro X Y f
    change (H.app S).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [(H.app S).map_id, Category.id_comp, Category.comp_id])

/-- This fixed-point square retains the same original native coefficient
composition; no completed modification equation is a material input. -/
theorem basedFixedPointNativeSquare_naturality
    {S T : B} (f : S ⟶ T) :
    (H.app T).map
        (((basedCompletionRealizationPoint anchor M a).naturality f).hom.app (Discrete.mk PUnit.unit)) ≫
      (H.naturality f).hom.app
        (((basedCompletionRealizationPoint anchor M a).app S).obj (Discrete.mk PUnit.unit)) ≫
      (N.map f.toLoc).toFunctor.map ((basedFixedPointNativeSquare anchor H a S).hom.app
        (Discrete.mk PUnit.unit)) =
    (basedFixedPointNativeSquare anchor H a T).hom.app (Discrete.mk PUnit.unit) ≫
      ((basedCompletionRealizationPoint anchor N
        ((H.app anchor.base).obj a)).naturality f).hom.app
        (Discrete.mk PUnit.unit) := by
  simpa only [basedCompletionRealizationPoint_naturality_hom_app, basedCompletionRealizationPoint_app_obj,
    basedFixedPointNativeSquare, NatIso.ofComponents_hom_app, Functor.comp_obj] using
    originalPointTriangle H (anchor.arrow S) f (anchor.arrow T)
      (anchor.triangle f) a

end BasedCompletionPoint

section TestedAdmittedReadout
attribute [local instance] NativeDecoratedTransport.originalJointAdmittedGroupoid
variable {B : Type r} [Category.{hr} B]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]
  (P : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily family tests J))
  (coherent : ParameterCoherence P)
  (extra : ∀ S, Records (P.decoration S) → Prop)
  (keep : ∀ {S T : B} (f : S ⟶ T) x, extra S x →
    extra T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily family tests J).map f.toLoc).toFunctor
      (P.decoration S) (P.decoration T) (P.map f)).obj x))

/-- The original admitted witnesses evaluate through D2's same reader into
the exact canonical tested semantic diagram family. -/
def originalTestedAdmittedReadout :
    FamilyComparison (admittedFamily P coherent extra (@keep))
      (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily family)) J) :=
  (admittedReadout P coherent extra (@keep)).comp
    (nativeTestedPrimitiveDiagramRecordEvaluation family tests J)
end TestedAdmittedReadout

section TestedOriginalAdmittedSquares
variable {B : Type r} [Category.{hr} B]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : B ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  (DV : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily familyV tests J))
  (DU : ParameterData.{_,_,q,hq} (nativeTestedPrimitiveDiagramRecordFamily familyU tests J))
  (parameters : ∀ S, DV.decoration S ⟶
    ((originalTestedPrimitiveContext familyV familyU tests J native).app S).op.toPseudoFunctor.comp
      (DU.decoration S))
  (witness : OriginalContextWitness
    (originalTestedPrimitiveContext familyV familyU tests J native) DV DU parameters)
  (fiberNatural : OriginalContextFiberNatural
    (originalTestedPrimitiveContext familyV familyU tests J native) DV DU parameters (@witness))
  (coherentV : ParameterCoherence DV) (coherentU : ParameterCoherence DU)
  (extraV : ∀ S, Records (DV.decoration S) → Prop)
  (extraU : ∀ S, Records (DU.decoration S) → Prop)
  (keepV : ∀ {S T : B} (f : S ⟶ T) x, extraV S x →
    extraV T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor
      (DV.decoration S) (DV.decoration T) (DV.map f)).obj x))
  (keepU : ∀ {S T : B} (f : S ⟶ T) x, extraU S x →
    extraU T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyU tests J).map f.toLoc).toFunctor
      (DU.decoration S) (DU.decoration T) (DU.map f)).obj x))
  (keepContext : ∀ S x, extraV S x → extraU S
    ((recordMap ((originalTestedPrimitiveContext familyV familyU tests J native).app S)
      (DV.decoration S) (DU.decoration S) (parameters S)).obj x))
  (joint : FamilyComparison (admittedFamily DV coherentV extraV (@keepV))
    (admittedFamily DU coherentU extraU (@keepU)))
  (appLaw : ∀ S, joint.app S = admittedMap
    ((originalTestedPrimitiveContext familyV familyU tests J native).app S)
    (DV.decoration S) (DU.decoration S) (parameters S) (extraV S) (extraU S) (keepContext S))
  (gammaLaw : ∀ {S T : B} (f : S ⟶ T)
    (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)),
    HEq ((ObjectProperty.ι (show ObjectProperty (Records (DU.decoration T)) from extraU T)).map
      ((joint.naturality f).hom.app x))
    ((originalContextSquare (originalTestedPrimitiveContext familyV familyU tests J native)
      DV DU parameters (@witness) (@fiberNatural) f).inv.app x.obj))
  (readoutLaw : ∀ S, joint.app S ⋙ (admittedReadout DU coherentU extraU (@keepU)).app S =
    (admittedReadout DV coherentV extraV (@keepV)).app S ⋙
      (originalTestedPrimitiveContext familyV familyU tests J native).app S)

/-- Paste only the original admitted readout, original D2 reader counit and
original shape/meaning comparison into the same fixed-diagram square. -/
def originalTestedAdmittedEndpointSquare
    {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J) (S : B) :
    ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).comp
      (diagramRestrictionFamilyComparison
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J ι)).app S ⋙
      (diagramFamilyComparison Kfix native).app S ≅
    joint.app S ⋙
      ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).comp
        (diagramRestrictionFamilyComparison
          (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J ι)).app S :=
  (Functor.isoWhiskerLeft
    ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).app S)
    (diagramFamilyShapeMeaningIso J ι native S)).symm ≪≫
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft ((admittedReadout DV coherentV extraV (@keepV)).app S)
      (originalTestedPrimitiveContextSquare familyV familyU tests J native S).symm ≪≫
      Functor.isoWhiskerRight (eqToIso ((readoutLaw S).symm))
        ((nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J).app S))
    (diagramRestriction ι)

include parameters witness fiberNatural keepContext appLaw gammaLaw in
/-- The square's coefficient naturality uses the same generated whole
six-face equation, reader counit and original shape modification. -/
theorem originalTestedAdmittedEndpointSquare_naturality
    {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J)
    {S T : B} (f : S ⟶ T)
    (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) :
    ((((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).comp
      (diagramRestrictionFamilyComparison
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J ι)).comp
      (diagramFamilyComparison Kfix native)).naturality f).hom.app x ≫
      ((diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) Kfix).map
        f.toLoc).toFunctor.map
      ((originalTestedAdmittedEndpointSquare familyV familyU tests J native DV DU
        coherentV coherentU extraV extraU (@keepV) (@keepU) joint readoutLaw ι S).hom.app x) =
    (originalTestedAdmittedEndpointSquare familyV familyU tests J native DV DU
      coherentV coherentU extraV extraU (@keepV) (@keepU) joint readoutLaw ι T).hom.app
      (((admittedFamily DV coherentV extraV (@keepV)).map f.toLoc).toFunctor.obj x) ≫
    ((joint.comp ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).comp
      (diagramRestrictionFamilyComparison
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J ι))).naturality f).hom.app x := by
  let rv := admittedReadout DV coherentV extraV (@keepV)
  let ru := admittedReadout DU coherentU extraU (@keepU)
  let ev := nativeTestedPrimitiveDiagramRecordEvaluation familyV tests J
  let eu := nativeTestedPrimitiveDiagramRecordEvaluation familyU tests J
  let h := originalTestedPrimitiveContext familyV familyU tests J native
  let nj := diagramFamilyComparison J native
  let nk := diagramFamilyComparison Kfix native
  let pv := originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)
  let pu := originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)
  let sv := diagramRestrictionFamilyComparison
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J ι
  let su := diagramRestrictionFamilyComparison
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)) J ι
  let raw S := eqToIso ((readoutLaw S).symm)
  have hnraw := fun {S T : B} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_naturalityOfSixFace joint rv ru h raw
    (fun {_ _} f x => originalRawRecordSixFace h DV DU parameters (@witness) (@fiberNatural)
      coherentV coherentU extraV extraU (@keepV) (@keepU) keepContext joint
      appLaw (@gammaLaw) readoutLaw f x) f x
  let reader S := originalTestedPrimitiveContextSquare familyV familyU tests J native S
  have hnreader := fun {S T : B} (f : S ⟶ T) (x : (nativeTestedPrimitiveDiagramRecordFamily familyV tests J).obj (.mk S)) =>
    originalDiagramCell_inverse (h.comp eu) (ev.comp nj) reader
    (fun {_ _} f x => originalTestedPrimitiveContextSquare_naturality
      familyV familyU tests J native f x) f x
  let first S := Functor.isoWhiskerLeft (rv.app S) (reader S).symm
  let second S := Functor.isoWhiskerRight (raw S) (eu.app S)
  have hnfirst := fun {S T : B} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerLeft rv (ev.comp nj) (h.comp eu)
    (fun S => (reader S).symm) hnreader f x
  have hnsecond := fun {S T : B} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerRight (rv.comp h) (joint.comp ru) eu raw hnraw f x
  have hnpaste := fun {S T : B} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_vertical (pv.comp nj) ((rv.comp h).comp eu) (joint.comp pu)
    first second
    (by
      intro S T f x
      simpa only [pv, first, originalTestedAdmittedReadout, FamilyComparison.comp,
        Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, NatIso.ofComponents_hom_app,
        Functor.comp_obj, Functor.map_comp, Category.assoc] using hnfirst f x)
    (by
      intro S T f x
      simpa only [pu, second, originalTestedAdmittedReadout, FamilyComparison.comp,
        Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom, NatIso.ofComponents_hom_app,
        Functor.comp_obj, Functor.map_comp, Category.assoc] using hnsecond f x) f x
  have hnrestrict := fun {S T : B} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerRight (pv.comp nj) (joint.comp pu) su
    (fun S => first S ≪≫ second S) hnpaste f x
  let shape S := diagramFamilyShapeMeaningIso J ι native S
  have hnshape := fun {S T : B} (f : S ⟶ T) (x : (diagramGroupoidFamily (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)) J).obj (.mk S)) =>
    originalDiagramCell_inverse (nj.comp su) (sv.comp nk) shape
    (fun {_ _} f x => (diagramShapeMeaning_modification ι native f x).symm) f x
  have hnshapeRead := fun {S T : B} (f : S ⟶ T) (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) =>
    originalDiagramCell_whiskerLeft pv (sv.comp nk) (nj.comp su)
    (fun S => (shape S).symm) hnshape f x
  have complete := originalDiagramCell_vertical ((pv.comp sv).comp nk) ((pv.comp nj).comp su)
    (joint.comp (pu.comp su))
    (fun S => (Functor.isoWhiskerLeft (pv.app S) (shape S)).symm)
    (fun S => Functor.isoWhiskerRight (first S ≪≫ second S) (su.app S))
    (by
      intro S T f x
      simpa only [FamilyComparison.comp, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
        Functor.mapIso_hom, NatIso.ofComponents_hom_app, Functor.map_comp,
        Category.assoc] using hnshapeRead f x)
    (by
      intro S T f x
      simpa only [FamilyComparison.comp, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
        Functor.mapIso_hom, NatIso.ofComponents_hom_app, Functor.map_comp,
        Category.assoc] using hnrestrict f x)
    f x
  simpa only [pv, pu, sv, su, nk, shape, first, second, raw, reader, rv, eu,
    originalTestedAdmittedEndpointSquare] using complete

end TestedOriginalAdmittedSquares

end SHIGURE.ConstrainedChanges
