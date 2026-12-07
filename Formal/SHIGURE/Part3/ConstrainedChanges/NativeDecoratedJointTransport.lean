import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointTotalCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeTensorJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeSpecifiedJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeCopyingJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeSetJointCoherence

/-! A thin use of the existing total lift for a generated native context comparison.
The native equations below are private intermediate proof arguments, supplied by
actual mode producers in the final consumer; they are not new user inputs.
-/

universe c hc d hd b hb j hj u x
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section WholeSquareReadback
variable {I : Type d} [Category.{hd} I]
  {F G H Q : TheorySemantics.{d,hd,c,hc} I}

/-- Read the existing total lift's mapped Cat arrow as the same native total functor. -/
private theorem totalLift_map_toFunctor (t : F ⟶ G) :
    ((totalLift (I := I)).map t).toFunctor = CoGrothendieck.map t := rfl

/-- The public hom functor and total pseudofunctor lift the same original modification. -/
private theorem totalLift_map₂_toNatTrans {α β : F ⟶ G} (m : α ⟶ β) :
    ((totalLift (I := I)).map₂ m).toNatTrans = (totalHomMap F G).map m := rfl

/-- The abstract mapped square is exactly the existing whole native total-category comparison. -/
private theorem mappedSquareHom_totalLift
    (t : F ⟶ G) (q : G ⟶ Q) (p : F ⟶ H) (t' : H ⟶ Q)
    (χ : t ≫ q ≅ p ≫ t') :
    (mappedSquareHom (totalLift (I := I)) t q p t' χ).toNatTrans =
      (totalSquare t q p t' χ).hom := by
  apply NatTrans.ext
  funext x
  simp only [mappedSquareHom, Cat.Hom₂.comp_app, totalLift_map₂_toNatTrans]
  simp [totalSquare, totalLift, CoGrothendieck.mapCompIso, Category.id_comp, Category.comp_id]
  let h := ((totalHomMap F Q).map χ.hom).app x
  change h = 𝟙 _ ≫ h ≫ 𝟙 _
  exact ((@Category.id_comp (TotalCategory Q) (Cat.str (Cat.of (TotalCategory Q)))
    _ _ (h ≫ 𝟙 _)).trans
      (@Category.comp_id (TotalCategory Q) (Cat.str (Cat.of (TotalCategory Q)))
        _ _ h)).symm
end WholeSquareReadback

section CoefficientComparisonReadback
variable {B : Type b} [Category.{hb} B] {I : Type d} [Category.{hd} I]
  (F : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)

/-- Read the mapped native coefficient unit as the actual composite family's unit. -/
private theorem mappedUnitHom_totalFamily (a : B) :
    (mappedUnitHom (totalLift (I := I)) (F.map (𝟙 a).toLoc) (F.mapId ⟨a⟩)).toNatTrans =
      (Cat.Hom.toNatIso ((totalCoefficientFamily F).mapId ⟨a⟩)).hom := rfl

/-- Read the mapped native join compositor as the inverse of the actual composite-family split comparison. -/
private theorem mappedProductHom_totalFamily {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a'') :
    (mappedProductHom (totalLift (I := I)) (F.map f.toLoc) (F.map g.toLoc)
      (F.map (f ≫ g).toLoc) (F.mapComp f.toLoc g.toLoc).symm).toNatTrans =
      (Cat.Hom.toNatIso ((totalCoefficientFamily F).mapComp f.toLoc g.toLoc)).inv := rfl
end CoefficientComparisonReadback

section GeneratedWholeComparison
variable {B : Type b} [Category.{hb} B] {I : Type d} [Category.{hd} I]

/-- Lift the already generated native maps and their proven joint equations to the original whole model families. -/
private def totalContextComparison
    (FV FU : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)
    (t : ∀ a, FV.obj ⟨a⟩ ⟶ FU.obj ⟨a⟩)
    (χ : ∀ {a a' : B} (f : a ⟶ a'), t a ≫ FU.map f.toLoc ≅ FV.map f.toLoc ≫ t a')
    (units : ∀ a, NativeUnitSquare (t a) (FV.map (𝟙 a).toLoc) (FU.map (𝟙 a).toLoc)
      (FV.mapId ⟨a⟩) (FU.mapId ⟨a⟩) (χ (𝟙 a)))
    (towers : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a''),
      NativeTowerSquare (t a) (t a') (t a'')
        (FV.map f.toLoc) (FV.map g.toLoc) (FV.map (f ≫ g).toLoc)
        (FU.map f.toLoc) (FU.map g.toLoc) (FU.map (f ≫ g).toLoc)
        (FV.mapComp f.toLoc g.toLoc).symm (FU.mapComp f.toLoc g.toLoc).symm
        (χ f) (χ g) (χ (f ≫ g))) :
    FamilyComparison (totalCoefficientFamily FV) (totalCoefficientFamily FU) where
  app a := CoGrothendieck.map (t a)
  naturality f := (totalSquare (t _) (FU.map f.toLoc) (FV.map f.toLoc) (t _) (χ f)).symm
  unit a x := by
    have lifted := mappedUnitSquare (totalLift (I := I)) (t a)
      (FV.map (𝟙 a).toLoc) (FU.map (𝟙 a).toLoc)
      (FV.mapId ⟨a⟩) (FU.mapId ⟨a⟩) (χ (𝟙 a)) (units a)
    have atx := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans lifted) x
    have positive :
        (totalSquare (t a) (FU.map (𝟙 a).toLoc) (FV.map (𝟙 a).toLoc) (t a) (χ (𝟙 a))).hom.app x ≫
          (CoGrothendieck.map (t a)).map
            ((Cat.Hom.toNatIso ((totalCoefficientFamily FV).mapId ⟨a⟩)).hom.app x) =
        (Cat.Hom.toNatIso ((totalCoefficientFamily FU).mapId ⟨a⟩)).hom.app
          ((CoGrothendieck.map (t a)).obj x) := by
      simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app,
        mappedSquareHom_totalLift, mappedUnitHom_totalFamily,
        totalLift_map_toFunctor, Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor,
        Functor.comp_obj, Functor.id_obj, eqToHom_refl,
        Category.id_comp, Category.comp_id] using atx
    apply (cancel_epi
      ((totalSquare (t a) (FU.map (𝟙 a).toLoc) (FV.map (𝟙 a).toLoc) (t a) (χ (𝟙 a))).hom.app x)).1
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_app_assoc] using positive.symm
  composition := by
    intro a a' a'' f g x
    let sqF := totalSquare (t a) (FU.map f.toLoc) (FV.map f.toLoc) (t a') (χ f)
    let sqG := totalSquare (t a') (FU.map g.toLoc) (FV.map g.toLoc) (t a'') (χ g)
    let sqFG := totalSquare (t a) (FU.map (f ≫ g).toLoc) (FV.map (f ≫ g).toLoc) (t a'') (χ (f ≫ g))
    let compV := Cat.Hom.toNatIso ((totalCoefficientFamily FV).mapComp f.toLoc g.toLoc)
    let compU := Cat.Hom.toNatIso ((totalCoefficientFamily FU).mapComp f.toLoc g.toLoc)
    let U := compU.symm.app ((CoGrothendieck.map (t a)).obj x)
    let W := sqFG.app x
    let C := (totalCoefficientMap FU g).mapIso (sqF.app x)
    let D := sqG.app ((totalCoefficientMap FV f).obj x)
    let E := (CoGrothendieck.map (t a'')).mapIso (compV.symm.app x)
    have lifted := mappedTowerSquare (totalLift (I := I)) (t a) (t a') (t a'')
      (FV.map f.toLoc) (FV.map g.toLoc) (FV.map (f ≫ g).toLoc)
      (FU.map f.toLoc) (FU.map g.toLoc) (FU.map (f ≫ g).toLoc)
      (FV.mapComp f.toLoc g.toLoc).symm (FU.mapComp f.toLoc g.toLoc).symm
      (χ f) (χ g) (χ (f ≫ g)) (towers f g)
    have atx := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans lifted) x
    have positive : U.hom ≫ W.hom = C.hom ≫ D.hom ≫ E.hom := by
      simpa only [U, W, C, D, E, sqF, sqG, sqFG, compV, compU,
        Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, Cat.associator_inv_app,
        mappedSquareHom_totalLift, mappedProductHom_totalFamily,
        totalLift_map_toFunctor, totalCoefficientMap, Cat.Hom.comp_toFunctor,
        Functor.comp_obj, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
        eqToHom_refl, Category.assoc, Category.id_comp, Category.comp_id] using atx
    have equal : U ≪≫ W = C ≪≫ D ≪≫ E := Iso.ext positive
    have backwards := congrArg Iso.inv equal
    simpa only [Iso.trans_inv, Category.assoc] using backwards

/-- Read the generated positive interchange while all native rows and coherence proofs remain abstract. -/
private theorem totalContextComparison_naturality
    (FV FU : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)
    (t : ∀ a, FV.obj ⟨a⟩ ⟶ FU.obj ⟨a⟩)
    (χ : ∀ {a a' : B} (f : a ⟶ a'), t a ≫ FU.map f.toLoc ≅ FV.map f.toLoc ≫ t a')
    (units : ∀ a, NativeUnitSquare (t a) (FV.map (𝟙 a).toLoc) (FU.map (𝟙 a).toLoc)
      (FV.mapId ⟨a⟩) (FU.mapId ⟨a⟩) (χ (𝟙 a)))
    (towers : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a''),
      NativeTowerSquare (t a) (t a') (t a'')
        (FV.map f.toLoc) (FV.map g.toLoc) (FV.map (f ≫ g).toLoc)
        (FU.map f.toLoc) (FU.map g.toLoc) (FU.map (f ≫ g).toLoc)
        (FV.mapComp f.toLoc g.toLoc).symm (FU.mapComp f.toLoc g.toLoc).symm
        (χ f) (χ g) (χ (f ≫ g)))
    {a a' : B} (f : a ⟶ a') :
    ((totalContextComparison FV FU t χ units towers).naturality f).symm =
      totalSquare (t a) (FU.map f.toLoc) (FV.map f.toLoc) (t a') (χ f) := rfl

/-- Retag the same generated positive comparison as data on the literal total categories, before choosing any mode. -/
private def totalContextComparisonInterchange
    (FV FU : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)
    (t : ∀ a, FV.obj ⟨a⟩ ⟶ FU.obj ⟨a⟩)
    (χ : ∀ {a a' : B} (f : a ⟶ a'), t a ≫ FU.map f.toLoc ≅ FV.map f.toLoc ≫ t a')
    (units : ∀ a, NativeUnitSquare (t a) (FV.map (𝟙 a).toLoc) (FU.map (𝟙 a).toLoc)
      (FV.mapId ⟨a⟩) (FU.mapId ⟨a⟩) (χ (𝟙 a)))
    (towers : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a''),
      NativeTowerSquare (t a) (t a') (t a'')
        (FV.map f.toLoc) (FV.map g.toLoc) (FV.map (f ≫ g).toLoc)
        (FU.map f.toLoc) (FU.map g.toLoc) (FU.map (f ≫ g).toLoc)
        (FV.mapComp f.toLoc g.toLoc).symm (FU.mapComp f.toLoc g.toLoc).symm
        (χ f) (χ g) (χ (f ≫ g)))
    {a a' : B} (f : a ⟶ a') :
    CoGrothendieck.map (t a) ⋙ totalCoefficientMap FU f ≅
      totalCoefficientMap FV f ⋙ CoGrothendieck.map (t a') :=
  ((totalContextComparison FV FU t χ units towers).naturality f).symm

/-- The literal-total-category readout is the same chosen native square, with no extra coherence input. -/
private theorem totalContextComparisonInterchange_eq
    (FV FU : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)
    (t : ∀ a, FV.obj ⟨a⟩ ⟶ FU.obj ⟨a⟩)
    (χ : ∀ {a a' : B} (f : a ⟶ a'), t a ≫ FU.map f.toLoc ≅ FV.map f.toLoc ≫ t a')
    (units : ∀ a, NativeUnitSquare (t a) (FV.map (𝟙 a).toLoc) (FU.map (𝟙 a).toLoc)
      (FV.mapId ⟨a⟩) (FU.mapId ⟨a⟩) (χ (𝟙 a)))
    (towers : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a''),
      NativeTowerSquare (t a) (t a') (t a'')
        (FV.map f.toLoc) (FV.map g.toLoc) (FV.map (f ≫ g).toLoc)
        (FU.map f.toLoc) (FU.map g.toLoc) (FU.map (f ≫ g).toLoc)
        (FV.mapComp f.toLoc g.toLoc).symm (FU.mapComp f.toLoc g.toLoc).symm
        (χ f) (χ g) (χ (f ≫ g)))
    {a a' : B} (f : a ⟶ a') :
    totalContextComparisonInterchange FV FU t χ units towers f =
      totalSquare (t a) (FU.map f.toLoc) (FV.map f.toLoc) (t a') (χ f) :=
  totalContextComparison_naturality FV FU t χ units towers f

/-- Public constructor for the already generated native total comparison.
Actual mode producers supply its native component cells from their owning rows;
the original private proof and all state actions remain unchanged. -/
def nativeContextJointComparison
    (FV FU : CoefficientTheoryFamily.{b,d,hb,hd,hc,c} B I)
    (t : ∀ a, FV.obj ⟨a⟩ ⟶ FU.obj ⟨a⟩)
    (χ : ∀ {a a' : B} (f : a ⟶ a'), t a ≫ FU.map f.toLoc ≅ FV.map f.toLoc ≫ t a')
    (units : ∀ a, NativeUnitSquare (t a) (FV.map (𝟙 a).toLoc) (FU.map (𝟙 a).toLoc)
      (FV.mapId ⟨a⟩) (FU.mapId ⟨a⟩) (χ (𝟙 a)))
    (towers : ∀ {a a' a'' : B} (f : a ⟶ a') (g : a' ⟶ a''),
      NativeTowerSquare (t a) (t a') (t a'')
        (FV.map f.toLoc) (FV.map g.toLoc) (FV.map (f ≫ g).toLoc)
        (FU.map f.toLoc) (FU.map g.toLoc) (FU.map (f ≫ g).toLoc)
        (FV.mapComp f.toLoc g.toLoc).symm (FU.mapComp f.toLoc g.toLoc).symm
        (χ f) (χ g) (χ (f ≫ g))) :
    FamilyComparison (totalCoefficientFamily FV) (totalCoefficientFamily FU) :=
  totalContextComparison FV FU t χ units towers

end GeneratedWholeComparison

section ActualJointComparisons
variable {K : Type d} [Category.{hd} K]

/-- Original tensor rows and their proven native unit/tower generate the entire context comparison. -/
def tensorContextJointComparison {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V) :
    FamilyComparison (totalCoefficientFamily (TensorTheory.chosenFullCoefficientFamily A V))
      (totalCoefficientFamily (TensorTheory.chosenFullCoefficientFamily A U)) :=
  totalContextComparison (TensorTheory.chosenFullCoefficientFamily A V)
    (TensorTheory.chosenFullCoefficientFamily A U)
    (fun R => TensorTheory.chosenContextChange A inside R)
    (fun f => tensorContextScalarModification A inside f)
    (tensorContextNativeUnit A inside) (fun f g => tensorContextNativeTower A inside f g)

/-- Original specified partial domains and the actual native unit/tower generate the whole comparison. -/
def specifiedContextJointComparison {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V) :
    FamilyComparison (totalCoefficientFamily (TensorTheory.Specified.chosenFullCoefficientFamily D V))
      (totalCoefficientFamily (TensorTheory.Specified.chosenFullCoefficientFamily D U)) :=
  totalContextComparison (TensorTheory.Specified.chosenFullCoefficientFamily D V)
    (TensorTheory.Specified.chosenFullCoefficientFamily D U)
    (fun R => TensorTheory.Specified.chosenContextChange D inside R)
    (fun f => specifiedContextScalarModification D inside f)
    (specifiedContextNativeUnit D inside) (fun f g => specifiedContextNativeTower D inside f g)

/-- Actual sheaf copying rows and their existing native unit/tower generate the whole context comparison. -/
def copyingContextJointComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    FamilyComparison (totalCoefficientFamily (D.copyingContextFamily V))
      (totalCoefficientFamily (D.copyingContextFamily U)) :=
  totalContextComparison (D.copyingContextFamily V) (D.copyingContextFamily U)
    (fun R => D.copyingContextChange inside R)
    (fun f => copyingContextScalarModification D inside f)
    (copyingContextNativeUnit D inside) (fun f g => copyingContextNativeTower D inside f g)

/-- The original constant set coefficients and canonical native context cell generate the whole comparison. -/
def setContextJointComparison (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    (L : Type b) [Category.{hb} L]
    {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    FamilyComparison (totalCoefficientFamily (D.setContextCoefficientFamily L V))
      (totalCoefficientFamily (D.setContextCoefficientFamily L U)) :=
  totalContextComparison (D.setContextCoefficientFamily L V) (D.setContextCoefficientFamily L U)
    (fun _ => setNativeContext D inside)
    (fun _ => constantContextNativeCell (setNativeContext D inside))
    (setContextNativeUnit D inside) (fun f g => setContextNativeTower D inside f g)

/-- The generated tensor comparison uses the same original whole native interchange, with positive orientation. -/
theorem tensorContextJointComparison_naturality {k : Type u} [CommRing k]
    {D : TensorTheory.ChosenInterpretations k K}
    (A : TensorTheory.ChosenIdentifications.{u,d,hd,x} D)
    {U V : TensorTheory.ChosenContextFamily A} (inside : U ≤ V)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((tensorContextJointComparison A inside).naturality f).symm =
      tensorContextScalarChi A inside f := rfl

/-- The specified comparison retains the same actual partial-model interchange. -/
theorem specifiedContextJointComparison_naturality {k : Type u} [CommRing k]
    (D : TensorTheory.Specified.ChosenContextInterpretations.{u,d,hd,x} k K)
    {U V : D.ContextFamily} (inside : U ≤ V)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((specifiedContextJointComparison D inside).naturality f).symm =
      specifiedContextScalarChi D inside f := by
  exact totalContextComparison_naturality
    (TensorTheory.Specified.chosenFullCoefficientFamily D V)
    (TensorTheory.Specified.chosenFullCoefficientFamily D U)
    (fun R => TensorTheory.Specified.chosenContextChange D inside R)
    (fun g => specifiedContextScalarModification D inside g)
    (specifiedContextNativeUnit D inside)
    (fun g h => specifiedContextNativeTower D inside g h) f

/-- The literal-category readout of the same generated copying comparison retains the original whole sheaf interchange. -/
theorem copyingContextJointComparison_naturality (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
    {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    @Eq
      (D.copyingContextModelRestriction inside R ⋙ totalCoefficientMap (D.copyingContextFamily U) f ≅
        totalCoefficientMap (D.copyingContextFamily V) f ⋙ D.copyingContextModelRestriction inside S)
      (totalContextComparisonInterchange (D.copyingContextFamily V) (D.copyingContextFamily U)
        (fun Q => D.copyingContextChange inside Q)
        (fun g => copyingContextScalarModification D inside g)
        (copyingContextNativeUnit D inside)
        (fun g h => copyingContextNativeTower D inside g h) f)
      (copyingContextScalarChi D inside f) := by
  exact totalContextComparisonInterchange_eq
    (D.copyingContextFamily V) (D.copyingContextFamily U)
    (fun Q => D.copyingContextChange inside Q)
    (fun g => copyingContextScalarModification D inside g)
    (copyingContextNativeUnit D inside)
    (fun g h => copyingContextNativeTower D inside g h) f
end ActualJointComparisons

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
