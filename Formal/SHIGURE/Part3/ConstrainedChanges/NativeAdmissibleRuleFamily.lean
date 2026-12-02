import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveAdmissibleRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChanges
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Rule outputs for the native theory semantics

The two carrier displays refer to raw structures before either theory's Laws
are tested. Reindexing the target's carriers requires only the sort map of
the interpretation. The semantic pullback enters after the independent checks.
The decoration family is indexed by the actual endpoint structures and the
actual carrier map, and may retain nontrivial witness comparisons.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

universe u j hj

namespace SHIGURE.ConstrainedChanges.NativeRuleRecords

open PrimitiveRecords

/-- The original family of carriers and the actual sort maps of a structure map. -/
def carrier (σ : Signature.{u}) : Structure σ ⥤ (σ.SortType → Type u) where
  obj X := X.carrier
  map g := fun s => asHom (g.onSort s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A structure map is determined by its functions on all sorted carriers. -/
instance (σ : Signature.{u}) : (carrier σ).Faithful where
  map_injective h := StructureMap.ext fun s x => congrFun (congrFun h s) x

variable {S T : Theory.{u}} (i : Interpretation S T)

/-- Raw target carriers at the translated sorts, also for a target failing its Laws. -/
def targetCarrier : Structure T.signature ⥤ (S.signature.SortType → Type u) :=
  carrier T.signature ⋙ Pi.comap (fun _ => Type u) i.onSort

/-- Decoration choices indexed by the two structures and their state map. -/
abbrev NativeDecorations :=
  Decorations.{_,_,_,_,_,_,j,hj} (carrier S.signature) (targetCarrier i)

variable (J : NativeDecorations i)

/-- Read the original structures and state functions at this recorded interpretation. -/
def rawChange (x : Raw J) : RawNativeChange i :=
  ⟨(left J).obj x, (right J).obj x, state J x⟩

variable (extra : Raw J → Prop)

/-- Written Laws of the two theories and the primitive preservation test for this state map. -/
def tests : Tests J where
  srcLaw := S.Holds
  tgtLaw := T.Holds
  preserves x := (rawChange i J x).rawPrimitivePreserves
  extra := extra

/-- The independently admissible output is precisely a lawful preserving native change
with the specified additional property. -/
theorem native_mem_iff (x : Raw J) :
    Q (tests i J extra) x ↔ (rawChange i J x).admissible (extra x) := Iff.rfl

/-- Take the actual source model after its written Laws have passed. -/
def sourceModel : Adm (tests i J extra) ⥤ Model S :=
  S.modelProperty.lift ((Q (tests i J extra)).ι ⋙ left J) (fun x => x.property.1)

/-- Take the actual target model after its written Laws have passed. -/
def targetModel : Adm (tests i J extra) ⥤ Model T :=
  T.modelProperty.lift ((Q (tests i J extra)).ι ⋙ right J) (fun x => x.property.2.1)

/-- The preserving morphism produced by the graph and formula tests of this record. -/
noncomputable def modelState (x : Adm (tests i J extra)) :
    (sourceModel i J extra).obj x ⟶ i.pullback.obj ((targetModel i J extra).obj x) :=
  (rawChange i J x.obj).actualModelHom x.property.1 x.property.2.1 x.property.2.2.1

/-- Comparisons of admitted records commute with their extracted model maps in the source fiber. -/
theorem modelState_square {x y : Adm (tests i J extra)} (g : x ⟶ y) :
    (sourceModel i J extra).map g ≫ modelState i J extra y =
      modelState i J extra x ≫ i.pullback.map ((targetModel i J extra).map g) := by
  apply Model.hom_ext
  intro s a
  exact congrFun (congrFun (square J g.hom) s) a

/-- The actual semantic state maps form a natural transformation as the records vary. -/
noncomputable def modelStates :
    sourceModel i J extra ⟶ targetModel i J extra ⋙ i.pullback where
  app := modelState i J extra
  naturality _ _ g := modelState_square i J extra g

/-- The total-category arrow over the recorded theory translation. -/
noncomputable def totalState (x : Adm (tests i J extra)) :
    TotalModel.ofModel S ((sourceModel i J extra).obj x) ⟶
      TotalModel.ofModel T ((targetModel i J extra).obj x) :=
  (rawChange i J x.obj).actualChange x.property.1 x.property.2.1 x.property.2.2.1

/-- The base of the admitted change is its original interpretation, including the chosen words. -/
theorem totalState_base (x : Adm (tests i J extra)) :
    (totalState i J extra x).base = Theory.ofInterpretation i := rfl

/-- The original state function at every carrier is recovered after all checks. -/
theorem totalState_onSort (x : Adm (tests i J extra)) (s : S.signature.SortType)
    (a : ((left J).obj x.obj).carrier s) :
    (totalState i J extra x).fiber.hom.onSort s a = state J x.obj s a := rfl


section Vertical

open Bicategory Opposite Pseudofunctor.CoGrothendieck

variable {B : Type*} [Category* B]
  (F : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat)
  {b c : B} (f : b ⟶ c)
  {A A' : F.obj ⟨op b⟩} {Z Z' : F.obj ⟨op c⟩}

attribute [local simp] PrelaxFunctor.map₂_eqToHom in
/-- A commuting square in the source fiber gives an actual square over the
original base arrow in the total category. -/
theorem vertical_square (a : A ⟶ A') (z : Z ⟶ Z')
    (h : A ⟶ (F.map f.op.toLoc).toFunctor.obj Z)
    (h' : A' ⟶ (F.map f.op.toLoc).toFunctor.obj Z')
    (comm : a ≫ h' = h ≫ (F.map f.op.toLoc).toFunctor.map z) :
    (ι F b).map a ≫ (⟨f, h'⟩ : (ι F b).obj A' ⟶ (ι F c).obj Z') =
      (⟨f, h⟩ : (ι F b).obj A ⟶ (ι F c).obj Z) ≫ (ι F c).map z := by
  apply Hom.ext _ _ (by simp)
  have cancel :
      (F.map f.op.toLoc).toFunctor.map ((F.mapId ⟨op c⟩).inv.toNatTrans.app Z') ≫
      (F.map f.op.toLoc).toFunctor.map ((F.mapId ⟨op c⟩).hom.toNatTrans.app Z') = 𝟙 _ :=
    ((F.map f.op.toLoc).toFunctor.mapIso ((Cat.Hom.toNatIso (F.mapId ⟨op c⟩)).app Z')).inv_hom_id
  simp [F.mapComp_id_right_inv_app, F.mapComp_id_left_inv_app,
    Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, ← NatTrans.naturality_assoc,
    ← Cat.Hom₂.comp_app, Category.assoc, reassoc_of% cancel]
  rw [← Category.assoc a h', comm, Category.assoc]

end Vertical

open Pseudofunctor.CoGrothendieck

/-- Inclusion of a chosen theory's models in the total model category. -/
noncomputable abbrev fiberInclusion (A : Theory.{u}) : Model A ⥤ TotalModel :=
  ι Theory.modelSemantics.toPseudoFunctor' A

/-- Comparing decorated records gives a square in the total category over
the original theory interpretation, with the original target before pullback. -/
theorem totalState_square {x y : Adm (tests i J extra)} (g : x ⟶ y) :
    (fiberInclusion S).map ((sourceModel i J extra).map g) ≫ totalState i J extra y =
      totalState i J extra x ≫ (fiberInclusion T).map ((targetModel i J extra).map g) :=
  vertical_square Theory.modelSemantics.toPseudoFunctor' (Theory.ofInterpretation i)
    ((sourceModel i J extra).map g) ((targetModel i J extra).map g)
    (modelState i J extra x) (modelState i J extra y) (modelState_square i J extra g)

/-- Assemble commuting components into a functor on the arrow category. -/
private def arrowsOfTransformation {C D : Type*} [Category* C] [Category* D]
    {L R : C ⥤ D} (η : L ⟶ R) : C ⥤ Arrow D where
  obj x := Arrow.mk (η.app x)
  map g := Arrow.homMk (L.map g) (R.map g) (η.naturality g)
  map_id x := by apply Arrow.hom_ext <;> simp
  map_comp f g := by apply Arrow.hom_ext <;> simp

/-- All endpoint comparisons are natural for the actual native total state arrow. -/
noncomputable def totalStates :
    sourceModel i J extra ⋙ fiberInclusion S ⟶ targetModel i J extra ⋙ fiberInclusion T where
  app := totalState i J extra
  naturality _ _ g := totalState_square i J extra g

/-- The full arrow-valued readout takes its squares from primitive comparisons. -/
noncomputable def totalArrows : Adm (tests i J extra) ⥤ Arrow TotalModel :=
  arrowsOfTransformation (totalStates i J extra)

/-- Forget witnesses of lawful native records to the actual change groupoid. -/
noncomputable def realChangeFunctorNative : Adm (tests i J extra) ⥤ ChangeGroupoid TotalModel where
  obj x := ⟨(totalArrows i J extra).obj x⟩
  map g := by
    letI : IsIso ((Q (tests i J extra)).ι.map g) := inferInstanceAs (IsIso g.hom)
    letI : IsIso g := isIso_of_reflects_iso g (Q (tests i J extra)).ι
    exact ⟨(totalArrows i J extra).mapIso (asIso g)⟩
  map_id x := by
    apply Core.hom_ext
    exact (totalArrows i J extra).map_id x
  map_comp f g := by
    apply Core.hom_ext
    exact (totalArrows i J extra).map_comp f g

/-- The forgotten comparison retains the vertical arrow induced by the raw source comparison. -/
theorem realChangeFunctorNative_map_left {x y : Adm (tests i J extra)} (g : x ⟶ y) :
    ((realChangeFunctorNative i J extra).map g).iso.hom.left =
      (fiberInclusion S).map ((sourceModel i J extra).map g) := rfl

/-- The forgotten comparison retains the vertical arrow induced by the raw target comparison. -/
theorem realChangeFunctorNative_map_right {x y : Adm (tests i J extra)} (g : x ⟶ y) :
    ((realChangeFunctorNative i J extra).map g).iso.hom.right =
      (fiberInclusion T).map ((targetModel i J extra).map g) := rfl

end SHIGURE.ConstrainedChanges.NativeRuleRecords
