import Formal.SHIGURE.Part3.ConstrainedChanges.NativeConditionalDiagramContextFamily

/-! # Conditional strict transport of original whole diagrams

The imported family reads the same original primitive records and all ordinary
edges. The original raw parameter and witness data generate their admitted
context comparison internally. The endpoint retains the arbitrary whole fixed
diagram and its original identification, before the two evaluated strict
presentations transport the same general selector witnesses.
-/

universe r j hj k hk a ha b hb c hc w hw q hq e
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
open NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section TestedOriginalAdmittedSquares
variable {R : Type r} [CommRing R]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : CommAlgCat.{r} R ⥤ A) (J : Type j) [Category.{hj} J]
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
  (keepV : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extraV S x →
    extraV T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor
      (DV.decoration S) (DV.decoration T) (DV.map f)).obj x))
  (keepU : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extraU S x →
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
  (gammaLaw : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : (admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)),
    HEq ((ObjectProperty.ι (show ObjectProperty (Records (DU.decoration T)) from extraU T)).map
      ((joint.naturality f).hom.app x))
    ((originalContextSquare (originalTestedPrimitiveContext familyV familyU tests J native)
      DV DU parameters (@witness) (@fiberNatural) f).inv.app x.obj))
  (readoutLaw : ∀ S, joint.app S ⋙ (admittedReadout DU coherentU extraU (@keepU)).app S =
    (admittedReadout DV coherentV extraV (@keepV)).app S ⋙
      (originalTestedPrimitiveContext familyV familyU tests J native).app S)

include parameters witness fiberNatural keepContext appLaw gammaLaw in
/-- Apply the existing first-pullback constructor to the same generated
admitted records, whole original K-diagram and internally generated point
square. Every modification equation is derived from the original data. -/
private def originalTestedAdmittedEndpointComparison
    {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J)
    (fixed : Kfix ⥤ (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj
      (.mk (CommAlgCat.of R R))) :
    FamilyComparison
      (coefficientDiagramRecordEndpointFamily
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
        (admittedFamily DV coherentV extraV (@keepV))
        (originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)) ι fixed)
      (coefficientDiagramRecordEndpointFamily
        (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU))
        (admittedFamily DU coherentU extraU (@keepU))
        (originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU))
        ι (fixed ⋙ native.app (CommAlgCat.of R R))) := by
  let m := tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)
  let n := tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)
  let av := (originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).comp
    (diagramRestrictionFamilyComparison m J ι)
  let au := (originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).comp
    (diagramRestrictionFamilyComparison n J ι)
  let bv := coefficientRealizationPoint (diagramGroupoidFamily m Kfix) (Core.mk fixed)
  let bu := coefficientRealizationPoint (diagramGroupoidFamily n Kfix)
    (Core.mk (fixed ⋙ native.app (CommAlgCat.of R R)))
  let nk := diagramFamilyComparison Kfix native
  let left S := originalTestedAdmittedEndpointSquare familyV familyU tests J native DV DU
    coherentV coherentU extraV extraU (@keepV) (@keepU) joint readoutLaw ι S
  let point S := originalFixedPointNativeSquare nk (Core.mk fixed) S ≪≫
    (Functor.leftUnitor (bu.app S)).symm
  have actualComparison := originalPullbackFamilyComparison av bv au bu joint
    (FamilyComparison.identity (terminalGroupoidFamily (B := CommAlgCat.{r} R))) nk left point
    (by
      intro S T f
      apply NatTrans.ext
      funext x
      have original := originalDiagramCell_sixFace joint av au nk left
        (fun {_ _} f x => originalTestedAdmittedEndpointSquare_naturality
          (familyV := familyV) (familyU := familyU) (tests := tests) (J := J) (native := native)
          (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness)
          (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU)
          (extraV := extraV) (extraU := extraU) (keepV := @keepV) (keepU := @keepU)
          (keepContext := keepContext) (joint := joint) (appLaw := appLaw)
          (gammaLaw := @gammaLaw) (readoutLaw := readoutLaw) ι f x)
        f x
      simpa only [CatCospanTransform.comp, CatCommSq.vComp_iso_hom_app, Iso.symm_hom,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj, Functor.comp_map, Functor.associator_hom_app,
        Functor.associator_inv_app, Category.id_comp, Category.comp_id,
        Category.assoc] using original)
    (by
      intro S T f
      apply NatTrans.ext
      funext x
      have hn : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T)
          (x : (terminalGroupoidFamily (B := CommAlgCat.{r} R)).obj (.mk S)),
          ((bv.comp nk).naturality f).hom.app x ≫
              ((diagramGroupoidFamily n Kfix).map f.toLoc).toFunctor.map
                ((point S).hom.app x) =
            (point T).hom.app
              (((terminalGroupoidFamily (B := CommAlgCat.{r} R)).map f.toLoc).toFunctor.obj x) ≫
              (((FamilyComparison.identity (terminalGroupoidFamily (B := CommAlgCat.{r} R))).comp
                bu).naturality f).hom.app x := by
        intro S T f x
        rcases x with ⟨⟨⟩⟩
        have terminalObj :
            ((terminalGroupoidFamily (B := CommAlgCat.{r} R)).map f.toLoc).toFunctor.obj
                (Discrete.mk PUnit.unit) = Discrete.mk PUnit.unit := rfl
        have pointHom (A : CommAlgCat.{r} R) :
            (point A).hom.app (Discrete.mk PUnit.unit) =
              (originalFixedPointNativeSquare nk (Core.mk fixed) A).hom.app
                (Discrete.mk PUnit.unit) := by
          change (originalFixedPointNativeSquare nk (Core.mk fixed) A).hom.app
              (Discrete.mk PUnit.unit) ≫ 𝟙 _ = _
          exact Category.comp_id _
        have identityNaturality :
            (((FamilyComparison.identity (terminalGroupoidFamily (B := CommAlgCat.{r} R))).comp
              bu).naturality f).hom.app (Discrete.mk PUnit.unit) =
            (bu.naturality f).hom.app (Discrete.mk PUnit.unit) := by
          change (bu.app T).map (𝟙 (Discrete.mk PUnit.unit)) ≫
            (bu.naturality f).hom.app (Discrete.mk PUnit.unit) = _
          calc
            _ = 𝟙 _ ≫ (bu.naturality f).hom.app (Discrete.mk PUnit.unit) :=
              congrArg (fun t => t ≫ (bu.naturality f).hom.app (Discrete.mk PUnit.unit))
                ((bu.app T).map_id (Discrete.mk PUnit.unit))
            _ = _ := Category.id_comp _
        change ((nk.app T).map ((bv.naturality f).hom.app (Discrete.mk PUnit.unit)) ≫
            (nk.naturality f).hom.app ((bv.app S).obj (Discrete.mk PUnit.unit))) ≫
            ((diagramGroupoidFamily n Kfix).map f.toLoc).toFunctor.map
              ((point S).hom.app (Discrete.mk PUnit.unit)) =
          (point T).hom.app
              (((terminalGroupoidFamily (B := CommAlgCat.{r} R)).map f.toLoc).toFunctor.obj
                (Discrete.mk PUnit.unit)) ≫
            (((FamilyComparison.identity (terminalGroupoidFamily (B := CommAlgCat.{r} R))).comp
              bu).naturality f).hom.app (Discrete.mk PUnit.unit)
        rw [terminalObj, pointHom S, pointHom T, identityNaturality]
        exact (Category.assoc _ _ _).trans
          (originalFixedPointNativeSquare_naturality
            (M := diagramGroupoidFamily m Kfix) (N := diagramGroupoidFamily n Kfix)
            nk (Core.mk fixed) (S := S) (T := T) f)
      have original := originalDiagramCell_sixFace
        (FamilyComparison.identity (terminalGroupoidFamily (B := CommAlgCat.{r} R)))
        bv bu nk point hn f x
      simpa only [CatCospanTransform.comp, CatCommSq.vComp_iso_hom_app, Iso.symm_hom,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj, Functor.comp_map, Functor.associator_hom_app,
        Functor.associator_inv_app, Category.id_comp, Category.comp_id,
        Category.assoc] using original)

  -- The actual constructor and declared endpoint differ only by thin wrappers
  -- and the literal (LocallyDiscrete.mk S).as projection in the fixed value.
  dsimp only [m, n, av, au, bv, bu, coefficientDiagramRecordEndpointFamily,
    endpointChangeFamily, LocallyDiscrete.as] at actualComparison ⊢
  exact actualComparison

end TestedOriginalAdmittedSquares

section TestedOriginalConditionalConsumer
attribute [local instance] NativeDecoratedTransport.originalJointAdmittedGroupoid
variable {R : Type r} [CommRing R]
  {A : Type a} [Category.{ha} A] {I : Type b} [Category.{hb} I]
  (familyV familyU : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A I)
  (tests : CommAlgCat.{r} R ⥤ A) (J : Type j) [Category.{hj} J]
  (native : FamilyComparison (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
    (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)))
  {Kfix : Type k} [Category.{hk} Kfix] (ι : Kfix ⥤ J)
  (fixed : Kfix ⥤ (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj
    (.mk (CommAlgCat.of R R))) (hinj : Function.Injective ι.obj)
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

/-- Generate the same whole original admitted-diagram comparison internally,
then apply the existing endpoint and arbitrary-selector strict constructors.
The original K-diagram, every primitive H, witness, outer alpha and evaluation
are retained; no resulting admitted comparison, point or strict equivalence
is a new material input. -/
def nativeTestedOriginalDiagramConditionalStrictTransport :=
  fun unitFiber compositionFiber
      (extraV : ∀ S, Records (DV.decoration S) → Prop)
      (extraU : ∀ S, Records (DU.decoration S) → Prop)
      (keepV : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extraV S x →
        extraV T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyV tests J).map f.toLoc).toFunctor
          (DV.decoration S) (DV.decoration T) (DV.map f)).obj x))
      (keepU : ∀ {S T : CommAlgCat.{r} R} (f : S ⟶ T) x, extraU S x →
        extraU T ((recordMap ((nativeTestedPrimitiveDiagramRecordFamily familyU tests J).map f.toLoc).toFunctor
          (DU.decoration S) (DU.decoration T) (DU.map f)).obj x))
      (keepContext : ∀ S x, extraV S x → extraU S
        ((recordMap ((originalTestedPrimitiveContext familyV familyU tests J native).app S)
          (DV.decoration S) (DU.decoration S) (parameters S)).obj x)) =>
  letI nativeAdmittedV (S : CommAlgCat.{r} R) :
      Groupoid ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)) :=
    @Groupoid.ofIsGroupoid
      ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S))
      (Cat.str ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S)))
      (inferInstanceAs (IsGroupoid
        ((show ObjectProperty (Records (DV.decoration S)) from extraV S).FullSubcategory)))
  letI nativeAdmittedU (S : CommAlgCat.{r} R) :
      Groupoid ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S)) :=
    @Groupoid.ofIsGroupoid
      ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S))
      (Cat.str ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S)))
      (inferInstanceAs (IsGroupoid
        ((show ObjectProperty (Records (DU.decoration S)) from extraU S).FullSubcategory)))
  fun EV EU WV WU evaluationV evaluationU values valuesNatural witnesses witnessesNatural
      selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare =>
  originalConditionalStrictPair
    (PV := coefficientDiagramRecordEndpointFamily
      (tests.toPseudoFunctor.comp (totalCoefficientFamily familyV))
      (admittedFamily DV coherentV extraV (@keepV))
      (originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)) ι fixed)
    (PU := coefficientDiagramRecordEndpointFamily
      (tests.toPseudoFunctor.comp (totalCoefficientFamily familyU))
      (admittedFamily DU coherentU extraU (@keepU))
      (originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU))
      ι (fixed ⋙ native.app (CommAlgCat.of R R)))
    (originalTestedAdmittedEndpointComparison
      (familyV := familyV) (familyU := familyU) (tests := tests) (J := J) (native := native)
      (DV := DV) (DU := DU) (parameters := parameters) (witness := @witness)
      (fiberNatural := @fiberNatural) (coherentV := coherentV) (coherentU := coherentU)
      (extraV := extraV) (extraU := extraU) (keepV := @keepV) (keepU := @keepU)
      (keepContext := keepContext)
      (joint := originalAdmittedJointComparison
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext)
      (appLaw := fun S => originalAdmittedJointComparison_app
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext S)
      (gammaLaw := fun {_S _T} f x => heq_of_eq (originalAdmittedJointComparison_comparison
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext f x))
      (readoutLaw := fun S => originalAdmittedJointComparison_readout
        (originalTestedPrimitiveContext familyV familyU tests J native)
        DV DU parameters @witness @fiberNatural coherentV coherentU unitFiber @compositionFiber
        extraV extraU @keepV @keepU keepContext S)
      ι fixed)
    EV EU WV WU evaluationV evaluationU values valuesNatural witnesses witnessesNatural
    selectV selectVNatural selectU selectUNatural evaluationSquare selectionSquare
    (fun S => Cat.of ((IsStrictExpandedDiagram (A := ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj (.mk S) : Type _))
      (C := ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S) : Type _)) ι
      (fixed ⋙ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).map
        (coefficientStructureMap S).toLoc).toFunctor)
      (show ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S) : Type _) ⥤
          Core (J ⥤ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj (.mk S) : Type _)) from
        ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).app S))).FullSubcategory))
    (fun S => Cat.of ((IsStrictExpandedDiagram (A := ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).obj (.mk S) : Type _))
      (C := ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S) : Type _)) ι
      ((fixed ⋙ native.app (CommAlgCat.of R R)) ⋙
        ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).map
          (coefficientStructureMap S).toLoc).toFunctor)
      (show ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S) : Type _) ⥤
          Core (J ⥤ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).obj (.mk S) : Type _)) from
        ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).app S))).FullSubcategory))
    (fun S =>
      (expandedDiagramStrictificationEquivalence (A := ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj (.mk S) : Type _))
      (C := ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S) : Type _)) ι
        (fixed ⋙ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).map
          (coefficientStructureMap S).toLoc).toFunctor)
        (show ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S) : Type _) ⥤
          Core (J ⥤ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj (.mk S) : Type _)) from
        ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).app S)) hinj).trans
      (expandedDiagramRecordEquivalence (A := ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj (.mk S) : Type _))
      (C := ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S) : Type _)) ι
        (fixed ⋙ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).map
          (coefficientStructureMap S).toLoc).toFunctor)
        (show ((admittedFamily DV coherentV extraV (@keepV)).obj (.mk S) : Type _) ⥤
          Core (J ⥤ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyV)).obj (.mk S) : Type _)) from
        ((originalTestedAdmittedReadout familyV tests J DV coherentV extraV (@keepV)).app S))))
    (fun S =>
      (expandedDiagramStrictificationEquivalence (A := ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).obj (.mk S) : Type _))
      (C := ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S) : Type _)) ι
        ((fixed ⋙ native.app (CommAlgCat.of R R)) ⋙
          ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).map
            (coefficientStructureMap S).toLoc).toFunctor)
        (show ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S) : Type _) ⥤
          Core (J ⥤ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).obj (.mk S) : Type _)) from
        ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).app S)) hinj).trans
      (expandedDiagramRecordEquivalence (A := ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).obj (.mk S) : Type _))
      (C := ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S) : Type _)) ι
        ((fixed ⋙ native.app (CommAlgCat.of R R)) ⋙
          ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).map
            (coefficientStructureMap S).toLoc).toFunctor)
        (show ((admittedFamily DU coherentU extraU (@keepU)).obj (.mk S) : Type _) ⥤
          Core (J ⥤ ((tests.toPseudoFunctor.comp (totalCoefficientFamily familyU)).obj (.mk S) : Type _)) from
        ((originalTestedAdmittedReadout familyU tests J DU coherentU extraU (@keepU)).app S))))

end TestedOriginalConditionalConsumer

end SHIGURE.ConstrainedChanges
