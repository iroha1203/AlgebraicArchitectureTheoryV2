import Formal.SHIGURE.Part2.Quotient.MarkingBundleGeometry
import Formal.SHIGURE.Part2.Quotient.RealizationFrameFunctor
import Formal.SHIGURE.Part2.Marked.SchemeCharts
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers

/-! # Scheme representation of the marking-forgetful test fibers

The actual universal marked family defines the marking-forgetful map.
Its invertible comma fiber over a realization is classified by surjective
markings of that realization's actual pullback. The classifier identifies
the fiber with the open surjective-marking scheme, retaining its original
projection to the test scheme.

## Implementation notes
The classifier transports the universal generators through the original
comma isomorphism. Its inverse uses the universal marked-scheme classifier
and an actual marking-preserving isomorphism. No geometric representation
or equivalence is accepted as an input.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section
universe u v w z

/-- Lifted discrete hom sets retain uniqueness at every universe. -/
private instance markingLiftedDiscreteHomSubsingleton {A : Type v}
    (a b : ULift.{w} (Discrete A)) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (a.down ⟶ b.down))

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank generators : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The exact universal-family point map used by the marking-forgetful morphism. -/
def markingForgetPointLeg : (representedScheme (Marked.markedScheme P generators rank)).StrongTrans
    (schemeRealizationCorePseudofunctor P rank) :=
  schemePoint _ (realizationCoreObject P rank (Marked.universalMarked P generators rank).obj.realization)

/-- The original invertible comma test fiber, without strictifying its comparison. -/
def markingForgetTwoFiber {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : SchemePF.{u} :=
  twoFiberProduct (markingForgetPointLeg P rank generators)
    (schemePoint _ (realizationCoreObject P rank E))

/-- The original structure isomorphism carried by an all-base core arrow. -/
private def markingCoreStructureIso {U : Scheme.{u}}
    {A B : Core (allSchemeRealizations P rank U)} (i : A ⟶ B) : A.of.obj.2 ≅ B.of.obj.2 where
  hom := i.iso.hom.hom.2
  inv := i.iso.inv.hom.2
  hom_inv_id := congrArg (fun f : A.of ⟶ A.of => f.hom.2) i.iso.hom_inv_id
  inv_hom_id := congrArg (fun f : B.of ⟶ B.of => f.hom.2) i.iso.inv_hom_id

/-- The actual pulled-back universal marked object at the first comma coordinate. -/
private def markingFiberSource {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U) :=
  (Marked.schemeMarkedPullback P generators rank x.obj.left.down.as
    (Marked.markedSchemeBase P generators rank)).obj (Marked.universalMarked P generators rank)

/-- The actual comma comparison identifies the two coefficient maps. -/
private theorem markingFiberBase {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U) :
    x.obj.left.down.as ≫ Marked.markedSchemeBase P generators rank = x.obj.right.down.as ≫ b :=
  Discrete.eq_of_hom x.obj.hom.iso.hom.hom.1

/-- The transported named generators of an actual comma representative. -/
def markingFiberMaps {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U)
    (s : sig.SortType) : Marked.freeModuleSheaf U (generators s) ⟶
      (Scheme.Modules.pullback x.obj.right.down.as).obj (E.obj.carrier s) :=
  (markingFiberSource P rank generators E x).obj.marking s ≫
    (markingCoreStructureIso P rank x.obj.hom).hom.onSort s

/-- Transport through the actual comma isomorphism preserves surjectivity. -/
theorem markingFiberMaps_epi {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U)
    (s : sig.SortType) : Epi (markingFiberMaps P rank generators E x s) := by
  haveI := (markingFiberSource P rank generators E x).property s
  change Epi (_ ≫ (schemeTensorCarrierIso (markingCoreStructureIso P rank x.obj.hom) s).hom)
  infer_instance

/-- The actual target realization with precisely the transported markings. -/
private def markingFiberTarget {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U) :
    Marked.SchemeMarkedRealization P generators rank (x.obj.right.down.as ≫ b) :=
  ⟨{ realization := (schemeRealizationPullback P rank b x.obj.right.down.as).obj E
     marking := markingFiberMaps P rank generators E x }, markingFiberMaps_epi P rank generators E x⟩

/-- The original comma comparison is an actual marking-preserving isomorphism. -/
private def markingFiberMarkedIso {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U) :
    (Marked.schemeMarkedBaseCongrFunctor P generators rank (markingFiberBase P rank generators E x)).obj
      (markingFiberSource P rank generators E x) ≅ markingFiberTarget P rank generators E x :=
  Marked.schemeMarkedIsoMk P generators rank _ _ (markingCoreStructureIso P rank x.obj.hom)
    (fun _ => rfl)

/-- The first comma coordinate is the marked-scheme classifier of its transported generators. -/
private theorem markingFiberClass {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U) :
    Marked.markedSchemePointEquiv P generators rank U (x.obj.right.down.as ≫ b)
      (Over.homMk x.obj.left.down.as (markingFiberBase P rank generators E x)) =
      Marked.markClass P generators rank (markingFiberTarget P rank generators E x) := by
  change Marked.relativeMarkPullback P generators rank
    (Marked.markClass P generators rank (Marked.universalMarked P generators rank)) _ = _
  rw [Marked.relativeMarkPullback_markClass]
  exact (Marked.markClass_eq_iff P generators rank _ _).mpr
    ⟨markingFiberMarkedIso P rank generators E x⟩

/-- Markings over every test map, with their actual categorical epimorphy. -/
private def markingTestData {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :=
  Σ g : U ⟶ T, {a : ∀ s, Marked.freeModuleSheaf U (generators s) ⟶
    (Scheme.Modules.pullback g).obj (E.obj.carrier s) // ∀ s, Epi (a s)}

/-- The classifier reads the original second projection and transported markings. -/
private def markingFiberClassify {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : Fiber (markingForgetTwoFiber P rank generators E) U) :
    markingTestData P rank generators E U :=
  ⟨x.obj.right.down.as, markingFiberMaps P rank generators E x, markingFiberMaps_epi P rank generators E x⟩

/-- A base equality and an actual primitive isomorphism give the original all-base core arrow. -/
private def markingCoreHom {U : Scheme.{u}} {b c : U ⟶ Spec (CommRingCat.of k)}
    (A : SchemeRealization P rank b) (B : SchemeRealization P rank c) (base : b = c)
    (i : A.obj ≅ B.obj) : realizationCoreObject P rank A ⟶ realizationCoreObject P rank B :=
  ⟨ObjectProperty.isoMk _ (Iso.prod (eqToIso (congrArg Discrete.mk base)) i)⟩

/-- A family of surjective markings is an actual marked pullback realization. -/
private def markingDataTarget {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : markingTestData P rank generators E U) :
    Marked.SchemeMarkedRealization P generators rank (a.1 ≫ b) :=
  ⟨{realization := (schemeRealizationPullback P rank b a.1).obj E, marking := a.2.1}, a.2.2⟩

/-- The actual marked-scheme classifier of a supplied surjective marking. -/
private def markingDataPoint {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : markingTestData P rank generators E U) :
    Over.mk (a.1 ≫ b) ⟶ Over.mk (Marked.markedSchemeBase P generators rank) :=
  (Marked.markedSchemePointEquiv P generators rank U (a.1 ≫ b)).symm
    (Marked.markClass P generators rank (markingDataTarget P rank generators E a))

/-- The classifier supplies an actual marking-preserving universal-pullback isomorphism. -/
private def markingDataIso {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : markingTestData P rank generators E U) :
    (Marked.schemeMarkedBaseCongrFunctor P generators rank (Over.w (markingDataPoint P rank generators E a))).obj
      ((Marked.schemeMarkedPullback P generators rank (markingDataPoint P rank generators E a).left
        (Marked.markedSchemeBase P generators rank)).obj (Marked.universalMarked P generators rank)) ≅
      markingDataTarget P rank generators E a := by
  apply Classical.choice
  apply (Marked.markClass_eq_iff P generators rank _ _).mp
  have h := (Marked.markedSchemePointEquiv P generators rank U (a.1 ≫ b)).apply_symm_apply
    (Marked.markClass P generators rank (markingDataTarget P rank generators E a))
  change Marked.relativeMarkPullback P generators rank
    (Marked.markClass P generators rank (Marked.universalMarked P generators rank))
      (markingDataPoint P rank generators E a) = _ at h
  rw [Marked.relativeMarkPullback_markClass] at h
  exact h

/-- An actual marking supplies an original object of the invertible comma fiber. -/
private def markingFiberOfData {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : markingTestData P rank generators E U) :
    Fiber (markingForgetTwoFiber P rank generators E) U := by
  let e := markingDataIso P rank generators E a
  let i : ((schemeRealizationPullback P rank (Marked.markedSchemeBase P generators rank)
      (markingDataPoint P rank generators E a).left).obj
        (Marked.universalMarked P generators rank).obj.realization).obj ≅
      ((schemeRealizationPullback P rank b a.1).obj E).obj :=
    { hom := e.hom.hom.realization.hom
      inv := e.inv.hom.realization.hom
      hom_inv_id := congrArg (fun f => f.hom.realization.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f => f.hom.realization.hom) e.inv_hom_id }
  let f := markingCoreHom P rank _ _ (Over.w (markingDataPoint P rank generators E a)) i
  exact ⟨⟨ULift.up (Discrete.mk (markingDataPoint P rank generators E a).left),
    ULift.up (Discrete.mk a.1), f⟩, inferInstanceAs (IsIso f)⟩

/-- The actual inverse comma construction recovers each original named generator map. -/
private theorem markingFiberMaps_ofData {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : markingTestData P rank generators E U) :
    markingFiberMaps P rank generators E (markingFiberOfData P rank generators E a) = a.2.1 := by
  funext s
  exact (markingDataIso P rank generators E a).hom.hom.preserves s

/-- Transporting the classified universal markings recovers each supplied marking. -/
private theorem markingFiberClassify_ofData {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (a : markingTestData P rank generators E U) :
    markingFiberClassify P rank generators E (markingFiberOfData P rank generators E a) = a := by
  unfold markingFiberClassify
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  apply Subtype.ext
  funext s
  exact (markingDataIso P rank generators E a).hom.hom.preserves s

/-- The actual marked classifier and epimorphic generators determine the entire comma object. -/
private theorem markingFiberClassify_injective {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Function.Injective (markingFiberClassify P rank generators E (U := U)) := by
  rintro ⟨⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, i⟩, hi⟩ ⟨⟨⟨⟨f'⟩⟩, ⟨⟨g'⟩⟩, j⟩, hj⟩ h
  have hg : g = g' := congrArg Sigma.fst h
  subst g'
  have hm := congrArg (fun a => a.1) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have ht : markingFiberTarget P rank generators E ⟨⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, i⟩, hi⟩ =
      markingFiberTarget P rank generators E ⟨⟨⟨⟨f'⟩⟩, ⟨⟨g⟩⟩, j⟩, hj⟩ := by
    unfold markingFiberTarget
    congr 2
  have hf : f = f' := congrArg (fun a => a.left)
    ((Marked.markedSchemePointEquiv P generators rank U (g ≫ b)).injective
      ((markingFiberClass P rank generators E ⟨⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, i⟩, hi⟩).trans
        ((congrArg (Marked.markClass P generators rank) ht).trans
          (markingFiberClass P rank generators E ⟨⟨⟨⟨f'⟩⟩, ⟨⟨g⟩⟩, j⟩, hj⟩).symm)))
  subst f'
  have hij : i = j := by
    apply CoreHom.ext
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply SchemeTensorStructure.Hom.ext
      intro s
      haveI : Epi ((markingFiberSource P rank generators E
          ⟨⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, i⟩, hi⟩).obj.marking s) :=
        (markingFiberSource P rank generators E ⟨⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, i⟩, hi⟩).property s
      exact (cancel_epi _).mp (congrFun hm s)
  subst j
  rfl

/-- The explicit comma classifier is a bijection on its actual objects. -/
private def markingFiberObjectEquiv {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Fiber (markingForgetTwoFiber P rank generators E) U ≃ markingTestData P rank generators E U :=
  Equiv.ofBijective (markingFiberClassify P rank generators E)
    ⟨markingFiberClassify_injective P rank generators E,
      fun a => ⟨markingFiberOfData P rank generators E a, markingFiberClassify_ofData P rank generators E a⟩⟩

/-- Parallel comma arrows are equal when the original two source categories are discrete. -/
private theorem markingCommaHom_ext {A : Type v} {B : Type w} {C : Type z}
    [Category A] [Category B] [Category C]
    [∀ a b : A, Subsingleton (a ⟶ b)] [∀ a b : B, Subsingleton (a ⟶ b)]
    {L : A ⥤ C} {R : B ⥤ C} {x y : IsoComma L R} (f g : x ⟶ y) : f = g := by
  apply ObjectProperty.hom_ext
  apply Comma.hom_ext <;> exact Subsingleton.elim _ _

/-- An actual comma arrow with discrete source coordinates forces equality of objects. -/
private theorem markingComma_eq_of_hom {A : Type v} {B : Type w} {C : Type z}
    [Category C] {L : ULift.{u+1} (Discrete A) ⥤ C} {R : ULift.{u+1} (Discrete B) ⥤ C}
    {x y : IsoComma L R} (m : x ⟶ y) : x = y := by
  rcases x with ⟨⟨a, b, i⟩, hi⟩
  rcases y with ⟨⟨a', b', j⟩, hj⟩
  have ha : a = a' := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom m.hom.left))
  have hb : b = b' := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom m.hom.right))
  subst a'
  subst b'
  have ml : m.hom.left = 𝟙 a := Subsingleton.elim _ _
  have mr : m.hom.right = 𝟙 b := Subsingleton.elim _ _
  have h := m.hom.w
  rw [ml, mr, L.map_id, R.map_id, Category.id_comp, Category.comp_id] at h
  change j = i at h
  subst j
  rfl

/-- A bijective object classifier of a discrete comma category gives its full categorical equivalence. -/
private def markingCommaDiscreteEquiv {A : Type v} {B : Type w} {C : Type z} {D : Type u}
    [Category C] (L : ULift.{u+1} (Discrete A) ⥤ C) (R : ULift.{u+1} (Discrete B) ⥤ C)
    (e : IsoComma L R ≃ D) : IsoComma L R ≌ Discrete D where
  functor := {
    obj := fun a => Discrete.mk (e a)
    map := fun f => eqToHom (congrArg (Discrete.mk ∘ e) (markingComma_eq_of_hom f))
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }
  inverse := Discrete.functor e.symm
  unitIso := NatIso.ofComponents (fun a => eqToIso (e.symm_apply_apply a).symm)
    (fun _ => markingCommaHom_ext _ _)
  counitIso := NatIso.ofComponents (fun a => eqToIso (congrArg Discrete.mk (e.apply_symm_apply a.as)))
    (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ => Subsingleton.elim _ _

/-- Each actual invertible comma fiber is the discrete set of actual surjective markings. -/
private def markingForgetFiberEquivalence {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    Fiber (markingForgetTwoFiber P rank generators E) U ≌
      Discrete (markingTestData P rank generators E U) :=
  markingCommaDiscreteEquiv _ _ (markingFiberObjectEquiv P rank generators E)

/-- The actual transported markings respect the native two-fiber pullback. -/
private theorem markingFiberMaps_pullback {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (x : Fiber (markingForgetTwoFiber P rank generators E) U) (h : V ⟶ U) :
    markingFiberMaps P rank generators E
      (((markingForgetTwoFiber P rank generators E).map h.op.toLoc).toFunctor.obj x) =
      pullMarkings E.obj.carrier generators x.obj.right.down.as h
        (markingFiberMaps P rank generators E x) := by
  funext s
  have hc := ((Marked.schemeMarkedPullbackComp P generators rank x.obj.left.down.as h
    (Marked.markedSchemeBase P generators rank)).hom.app
      (Marked.universalMarked P generators rank)).hom.preserves s
  change (freeModuleSheafPullbackIso h (generators s)).inv ≫
      (Scheme.Modules.pullback h).map ((markingFiberSource P rank generators E x).obj.marking s) ≫
        (Scheme.Modules.pullbackComp h x.obj.left.down.as).hom.app _ = _ at hc
  change ((Marked.schemeMarkedPullback P generators rank (h ≫ x.obj.left.down.as)
      (Marked.markedSchemeBase P generators rank)).obj (Marked.universalMarked P generators rank)).obj.marking s ≫
    ((Scheme.Modules.pullbackComp h x.obj.left.down.as).inv.app _ ≫
      (Scheme.Modules.pullback h).map ((markingCoreStructureIso P rank x.obj.hom).hom.onSort s) ≫
        (Scheme.Modules.pullbackComp h x.obj.right.down.as).hom.app _) = _
  rw [← hc]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  unfold pullMarkings markingFiberMaps
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rfl

/-- Pulling back the explicit inverse comma representative retains its original marking data. -/
private theorem markingFiberMaps_pullback_ofData {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (a : markingTestData P rank generators E U) (h : V ⟶ U) :
    markingFiberMaps P rank generators E
      (((markingForgetTwoFiber P rank generators E).map h.op.toLoc).toFunctor.obj
        (markingFiberOfData P rank generators E a)) =
      pullMarkings E.obj.carrier generators a.1 h a.2.1 := by
  have hm := markingFiberMaps_pullback P rank generators E (markingFiberOfData P rank generators E a) h
  change markingFiberMaps P rank generators E
      (((markingForgetTwoFiber P rank generators E).map h.op.toLoc).toFunctor.obj
        (markingFiberOfData P rank generators E a)) =
    pullMarkings E.obj.carrier generators a.1 h
      (markingFiberMaps P rank generators E (markingFiberOfData P rank generators E a)) at hm
  rw [markingFiberMaps_ofData] at hm
  exact hm

/-- Literal marking data keep their projection and maps separate before native specialization. -/
private theorem markingFiberMaps_pullback_ofMaps {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (g : U ⟶ T) (a : {a : ∀ s, Marked.freeModuleSheaf U (generators s) ⟶
      (Scheme.Modules.pullback g).obj (E.obj.carrier s) // ∀ s, Epi (a s)}) (h : V ⟶ U) :
    markingFiberMaps P rank generators E
      (((markingForgetTwoFiber P rank generators E).map h.op.toLoc).toFunctor.obj
        (markingFiberOfData P rank generators E ⟨g, a⟩)) =
      pullMarkings E.obj.carrier generators g h a.1 :=
  markingFiberMaps_pullback_ofData P rank generators E ⟨g, a⟩ h

/-- Scheme maps to a scheme over T are exactly their original slice points. -/
private def markingMapsOverSigmaEquiv {T : Scheme.{u}} (M : Over T) (U : Scheme.{u}) :
    (U ⟶ M.left) ≃ Σ g : U ⟶ T, (Over.mk g ⟶ M) := by
  let e (g : U ⟶ T) : (Over.mk g ⟶ M) ≃ {f : U ⟶ M.left // f ≫ M.hom = g} := {
    toFun := fun a => ⟨a.left, Over.w a⟩
    invFun := fun a => Over.homMk a.1 a.2
    left_inv := fun _ => Over.OverMorphism.ext rfl
    right_inv := fun _ => Subtype.ext rfl }
  exact (Equiv.sigmaFiberEquiv (fun f : U ⟶ M.left => f ≫ M.hom)).symm.trans
    (Equiv.sigmaCongrRight fun g => (e g).symm)

/-- The marking scheme classifies actual surjective markings with their original test projection. -/
private def markingSchemeTestEquiv {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    (U ⟶ (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left) ≃
      markingTestData P rank generators E U :=
  (markingMapsOverSigmaEquiv (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators) U).trans
    (Equiv.sigmaCongrRight fun g =>
      markingSchemePoints E.obj.carrier (fun s => (E.property.1 s).1) generators g)

/-- The universal marking classifier is natural before any comma data is specialized. -/
private theorem markingSchemePoints_id_natural {T U : Scheme.{u}} {S : Type u} [Finite S]
    (M : S → T.Modules) (hM : ∀ s, IsFiniteLocallyFreeModule (M s))
    (m : S → ℕ) (h : U ⟶ (markingScheme M hM m).left) :
    pullMarkings M m (markingScheme M hM m).hom h
      (markingSchemePoints M hM m (markingScheme M hM m).hom
        (𝟙 (markingScheme M hM m))).1 =
    (markingSchemePoints M hM m (h ≫ (markingScheme M hM m).hom)
      (Over.homMk h rfl)).1 := by
  have hn := markingSchemePoints_natural M hM m (markingScheme M hM m).hom h
    (𝟙 (markingScheme M hM m))
  simpa only [Category.comp_id] using hn.symm

/-- The universal markings on the actual open marking scheme. -/
private def markingUniversalData {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : markingTestData P rank generators E
      (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left :=
  ⟨(markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom,
    markingSchemePoints E.obj.carrier (fun s => (E.property.1 s).1) generators
      (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom
      (𝟙 (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators))⟩

/-- The actual universal markings define a genuine point of the original test two-fiber. -/
def markingForgetUniversalPoint {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Fiber (markingForgetTwoFiber P rank generators E)
      (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left :=
  markingFiberOfData P rank generators E (markingUniversalData P rank generators E)

/-- The universal comma point supplies the native all-scheme forward transformation. -/
def markingForgetPointMap {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (representedScheme (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left).StrongTrans
      (markingForgetTwoFiber P rank generators E) :=
  schemePoint _ (markingForgetUniversalPoint P rank generators E)

/-- The raw universal marking readout commutes with every actual scheme pullback. -/
private theorem markingForgetUniversalMaps_pullback {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (h : U ⟶ (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left) :
    markingFiberMaps P rank generators E
      (((markingForgetTwoFiber P rank generators E).map h.op.toLoc).toFunctor.obj
        (markingForgetUniversalPoint P rank generators E)) =
    (markingSchemePoints E.obj.carrier (fun s => (E.property.1 s).1) generators
      (h ≫ (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom)
      (Over.homMk h rfl)).1 := by
  unfold markingForgetUniversalPoint markingUniversalData
  rw [markingFiberMaps_pullback_ofMaps, markingSchemePoints_id_natural]

/-- The native universal-point map classifies precisely the original test-scheme marking. -/
private theorem markingForgetPointMap_classifies {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (h : U ⟶ (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left) :
    markingFiberClassify P rank generators E
      (((markingForgetPointMap P rank generators E).app (.mk (op U))).toFunctor.obj
        (ULift.up (Discrete.mk h))) = markingSchemeTestEquiv P rank generators E U h := by
  unfold markingFiberClassify
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  apply Subtype.ext
  change markingFiberMaps P rank generators E
    (((markingForgetTwoFiber P rank generators E).map h.op.toLoc).toFunctor.obj
      (markingForgetUniversalPoint P rank generators E)) =
    (markingSchemePoints E.obj.carrier (fun s => (E.property.1 s).1) generators
      (h ≫ (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom)
      (Over.homMk h rfl)).1
  exact markingForgetUniversalMaps_pullback P rank generators E h

/-- The explicit inverse of a discrete classifier lifts to the universe of scheme fibers. -/
private def markingLiftedClassifierEquivalence {A : Type v} [Category.{w} A]
    {I : Type u} {J : Type z} (p : I ≃ J) (e : A ≌ Discrete J) :
    ULift.{u+1} (Discrete I) ≌ A :=
  ((ULift.equivalence (C := Discrete I)).symm.trans (Discrete.equivalence p)).trans e.symm

/-- Read the entire abstract forward functor before specializing to actual marking data. -/
private theorem markingLiftedClassifierEquivalence_functor {A : Type v} [Category.{w} A]
    {I : Type u} {J : Type z} (p : I ≃ J) (e : A ≌ Discrete J) :
    (markingLiftedClassifierEquivalence p e).functor =
      ((ULift.downFunctor : ULift.{u+1} (Discrete I) ⥤ Discrete I) ⋙
        (Discrete.equivalence p).functor) ⋙ e.inverse := rfl

/-- Equality of values gives the unique comparison of functors into a discrete category. -/
private def markingDiscreteNatIsoOfValues {A : Type v} [Category.{w} A] {I : Type z}
    (L M : A ⥤ Discrete I) (h : ∀ a, (L.obj a).as = (M.obj a).as) : L ≅ M :=
  NatIso.ofComponents (fun a => eqToIso (congrArg Discrete.mk (h a)))
    (fun _ => Subsingleton.elim _ _)

/-- Compare a functor with a classified inverse without expanding the actual classifiers. -/
private def markingCompareThroughEquivalence {A : Type u} {B : Type v} {C : Type w}
    [Category A] [Category B] [Category C] (L : A ⥤ B) (e : B ≌ C)
    (K : A ⥤ C) (h : L ⋙ e.functor ≅ K) : L ≅ K ⋙ e.inverse :=
  (e.fullyFaithfulFunctor.whiskeringRight A).preimageIso
    (h ≪≫ Functor.isoWhiskerLeft K e.counitIso.symm ≪≫
      (Functor.associator K e.inverse e.functor).symm)

/-- On each test scheme, the marking classifier gives an equivalence with the original comma fiber. -/
private def markingForgetTestEquivalence {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    Fiber (representedScheme (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left) U ≌
      Fiber (markingForgetTwoFiber P rank generators E) U :=
  markingLiftedClassifierEquivalence (markingSchemeTestEquiv P rank generators E U)
    (markingForgetFiberEquivalence P rank generators E U)

/-- The original native point map has precisely the classified values on every test object. -/
private def markingForgetClassifierIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    (((markingForgetPointMap P rank generators E).app (.mk (op U))).toFunctor ⋙
      (markingForgetFiberEquivalence P rank generators E U).functor) ≅
    ULift.downFunctor ⋙ (Discrete.equivalence (markingSchemeTestEquiv P rank generators E U)).functor :=
  markingDiscreteNatIsoOfValues _ _ (by
    rintro ⟨⟨h⟩⟩
    exact markingForgetPointMap_classifies P rank generators E h)

/-- The fiberwise equivalence keeps the actual universal-point transformation as its forward map. -/
private def markingForgetPointMap_appIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    ((markingForgetPointMap P rank generators E).app (.mk (op U))).toFunctor ≅
      (markingForgetTestEquivalence P rank generators E U).functor := by
  let L := ((markingForgetPointMap P rank generators E).app (.mk (op U))).toFunctor
  let e := markingForgetFiberEquivalence P rank generators E U
  let K := ULift.downFunctor ⋙ (Discrete.equivalence (markingSchemeTestEquiv P rank generators E U)).functor
  have h : L ⋙ e.functor ≅ K := markingForgetClassifierIso P rank generators E U
  have c : L ≅ K ⋙ e.inverse := markingCompareThroughEquivalence L e K h
  exact c ≪≫ eqToIso (markingLiftedClassifierEquivalence_functor
    (markingSchemeTestEquiv P rank generators E U) e).symm

/-- The actual universal markings represent the entire two-fiber on all schemes. -/
def markingForgetEquivalence {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    Bicategory.Equivalence
      (representedScheme (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left)
      (markingForgetTwoFiber P rank generators E) :=
  PseudofunctorEquivalenceOfFibers.equivalence (markingForgetPointMap P rank generators E)
    (fun a => markingForgetTestEquivalence P rank generators E (unop a.as))
    (fun a => markingForgetPointMap_appIso P rank generators E (unop a.as))

/-- Actual represented target fibers have unique parallel arrows through their native category. -/
private theorem markingRepresentedHom_ext {T U : Scheme.{u}}
    {a b : Fiber (representedScheme T) U} (f g : a ⟶ b) : f = g :=
  @Subsingleton.elim (a.down ⟶ b.down) inferInstance f g

/-- Equality of represented target values gives their unique strong-transformation comparison. -/
private def markingRepresentedTransIsoOfValues {F : SchemePF.{u}} {T : Scheme.{u}}
    (f g : F.StrongTrans (representedScheme T))
    (h : ∀ (U : Scheme.{u}) (a : Fiber F U),
      (f.app (.mk (op U))).toFunctor.obj a = (g.app (.mk (op U))).toFunctor.obj a) : TransIso f g := by
  refine Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x => eqToIso (h (unop a.as) x))
      (fun _ => markingRepresentedHom_ext (T := T) (U := unop a.as) _ _))) ?_
  intro a b k
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact markingRepresentedHom_ext (T := T) (U := unop b.as) _ _

/-- The universal-point map preserves the original open marking scheme's projection. -/
def markingForgetPointMap_over {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : TransIso
    (Pseudofunctor.StrongTrans.vcomp (markingForgetPointMap P rank generators E)
      (twoFiberProjection₂ (markingForgetPointLeg P rank generators)
        (schemePoint _ (realizationCoreObject P rank E))))
    (representedSchemeMap (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom) :=
  markingRepresentedTransIsoOfValues _ _ (by
    rintro U ⟨⟨h⟩⟩
    apply ULift.ext
    apply Discrete.ext
    rfl)

/-- The exact marking-forgetful test fiber is represented by the actual open scheme of surjective markings. -/
def markingForgetRepresentationAux {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    SchemeRepresentationOver
      (twoFiberProduct
        (schemePoint (schemeRealizationCorePseudofunctor P rank) (realizationCoreObject P rank (Marked.universalMarked P generators rank).obj.realization))
        (schemePoint (schemeRealizationCorePseudofunctor P rank) (realizationCoreObject P rank E)))
      (twoFiberProjection₂
        (schemePoint (schemeRealizationCorePseudofunctor P rank) (realizationCoreObject P rank (Marked.universalMarked P generators rank).obj.realization))
        (schemePoint (schemeRealizationCorePseudofunctor P rank) (realizationCoreObject P rank E))) where
  total := (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left
  projection := (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom
  equivalence := markingForgetEquivalence P rank generators E
  over := markingForgetPointMap_over P rank generators E

/-- The representing total scheme is the original open surjective-marking scheme. -/
theorem markingForgetRepresentationAux_total {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (markingForgetRepresentationAux P rank generators E).total =
      (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).left := rfl

/-- The represented projection is the original native marking projection. -/
theorem markingForgetRepresentationAux_projection {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (markingForgetRepresentationAux P rank generators E).projection =
      (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) generators).hom := rfl

end
end SHIGURE.RealizationFamilies.Quotient
