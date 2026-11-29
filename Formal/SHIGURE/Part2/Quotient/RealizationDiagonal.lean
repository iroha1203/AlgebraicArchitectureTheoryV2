import Formal.SHIGURE.Part2.Quotient.AllBaseRealizationIsoScheme
import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Stack.IsoCommaDiagonal
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers

/-! # The actual scheme-represented realization diagonal

The all-base isomorphism scheme retains the equality locus of the two
coefficient maps. Its universal isomorphism gives an actual point of the
iso-comma two-fiber of the diagonal. Classification of every further test
point identifies the entire two-fiber, including its projection.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section
universe u v w z l

/-- Lower the lifted right coordinate of a genuine iso-comma object. -/
private def isoCommaLowerRight {A : Type u} {B : Type v} {C : Type w}
    [Category A] [Category B] [Category C]
    (L : A ⥤ C) (R : ULift.{z} B ⥤ C) :
    IsoComma L R ⥤ IsoComma L (ULift.upFunctor ⋙ R) where
  obj x := ⟨⟨x.obj.left, x.obj.right.down, x.obj.hom⟩, x.property⟩
  map f := ObjectProperty.homMk {
    left := f.hom.left
    right := f.hom.right
    w := f.hom.w }
  map_id _ := by apply ObjectProperty.hom_ext; apply Comma.hom_ext <;> rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply Comma.hom_ext <;> rfl

/-- Raise the right coordinate, retaining the original comparison arrow. -/
private def isoCommaRaiseRight {A : Type u} {B : Type v} {C : Type w}
    [Category A] [Category B] [Category C]
    (L : A ⥤ C) (R : ULift.{z} B ⥤ C) :
    IsoComma L (ULift.upFunctor ⋙ R) ⥤ IsoComma L R where
  obj x := ⟨⟨x.obj.left, ULift.up x.obj.right, x.obj.hom⟩, x.property⟩
  map f := ObjectProperty.homMk {
    left := f.hom.left
    right := f.hom.right
    w := f.hom.w }
  map_id _ := by apply ObjectProperty.hom_ext; apply Comma.hom_ext <;> rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply Comma.hom_ext <;> rfl

/-- Lifting a discrete parameter changes neither the actual comma objects
nor their comparisons, and gives this explicit equivalence. -/
private def isoCommaLiftedRightEquivalence {A : Type u} {B : Type v} {C : Type w}
    [Category A] [Category B] [Category C]
    (L : A ⥤ C) (R : ULift.{z} B ⥤ C) :
    IsoComma L R ≌ IsoComma L (ULift.upFunctor ⋙ R) where
  functor := isoCommaLowerRight L R
  inverse := isoCommaRaiseRight L R
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left
      simp only [Category.comp_id, Category.id_comp]
    · change f.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.right
      simp only [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left
      simp only [Category.comp_id, Category.id_comp]
    · change f.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.right
      simp only [Category.comp_id, Category.id_comp])
  functor_unitIso_comp _ := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _

/-- The native lifted-discrete diagonal fiber retains the chosen parameter
and the actual isomorphism read from its two comparison arrows. -/
private def liftedDiagonalCommaEquivalence {C : Type u} [Groupoid.{v} C]
    {I : Type w} (R : ULift.{z} (Discrete I) ⥤ C × C) :
    IsoComma (Functor.diag C) R ≌
      Discrete (Σ i : I, (R.obj (ULift.up (Discrete.mk i))).1 ≅
        (R.obj (ULift.up (Discrete.mk i))).2) :=
  (isoCommaLiftedRightEquivalence (Functor.diag C) R).trans
    (diagonalIsoCommaEquivalence (ULift.upFunctor ⋙ R))

/-- The lifted calculation reads the original iso-comma comparisons. -/
private theorem liftedDiagonalCommaEquivalence_obj {C : Type u} [Groupoid.{v} C]
    {I : Type w} (R : ULift.{z} (Discrete I) ⥤ C × C)
    (x : IsoComma (Functor.diag C) R) :
    (liftedDiagonalCommaEquivalence R).functor.obj x =
      Discrete.mk ⟨x.obj.right.down.as,
        (asIso x.obj.hom.1).symm ≪≫ asIso x.obj.hom.2⟩ := rfl

/-- A core isomorphism retains exactly its original structure isomorphism. -/
private def coreStructureIsoEquiv {C : Type u} [Category.{v} C] (E F : Core C) :
    (E ≅ F) ≃ (E.of ≅ F.of) where
  toFun e := e.hom.iso
  invFun e := Core.isoMk e
  left_inv e := by
    apply Iso.ext
    apply CoreHom.ext
    rfl
  right_inv _ := rfl

/-- A slice morphism is its original test map satisfying the slice triangle. -/
private def sliceHomFiberEquiv {T : Scheme.{u}} (I : Over T) (U : Scheme.{u})
    (g : U ⟶ T) : (Over.mk g ⟶ I) ≃ {f : U ⟶ I.left // f ≫ I.hom = g} where
  toFun a := ⟨a.left, Over.w a⟩
  invFun a := Over.homMk a.1 a.2
  left_inv _a := Over.OverMorphism.ext rfl
  right_inv _a := Subtype.ext rfl

/-- Maps to an actual scheme over T are the dependent family of its
original slice points, with no chosen coefficient map on the test scheme. -/
private def schemeMapsOverSigmaEquiv {T : Scheme.{u}} (I : Over T) (U : Scheme.{u}) :
    (U ⟶ I.left) ≃ Σ g : U ⟶ T, (Over.mk g ⟶ I) :=
  (Equiv.sigmaFiberEquiv (fun f : U ⟶ I.left => f ≫ I.hom)).symm.trans
    (Equiv.sigmaCongrRight fun g => (sliceHomFiberEquiv I U g).symm)

/-- A classifier of lifted discrete points followed by an actual fiber
inverse gives an equivalence; all categories and functors stay abstract. -/
private def liftedClassifierEquivalence {A : Type u} [Category.{v} A]
    {I : Type w} {J : Type z} (p : I ≃ J) (e : A ≌ Discrete J) :
    ULift.{l} (Discrete I) ≌ A :=
  ((ULift.equivalence (C := Discrete I)).symm.trans (Discrete.equivalence p)).trans e.symm

/-- The whole forward functor of the abstract classifier equivalence. -/
private theorem liftedClassifierEquivalence_functor {A : Type u} [Category.{v} A]
    {I : Type w} {J : Type z} (p : I ≃ J) (e : A ≌ Discrete J) :
    (liftedClassifierEquivalence p e : ULift.{l} (Discrete I) ≌ A).functor =
      ((ULift.downFunctor : ULift.{l} (Discrete I) ⥤ Discrete I) ⋙
        (Discrete.equivalence p).functor) ⋙ e.inverse := rfl

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The original realization fiber carries its actual core groupoid structure. -/
private instance realizationDiagonalFiberGroupoid (T : Scheme.{u}) :
    Groupoid (Fiber (schemeRealizationCorePseudofunctor P rank) T) :=
  inferInstanceAs (Groupoid (Core (allSchemeRealizations P rank T)))

/-- The original all-base isomorphism scheme classifies every test map as
its structural projection and the corresponding actual core isomorphism. -/
def realizationDiagonalPointEquiv {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    (U ⟶ (allBaseRealizationIsoScheme P rank E.of F.of).left) ≃
      Σ g : U ⟶ T,
        ((schemeRealizationCorePseudofunctor P rank).map g.op.toLoc).toFunctor.obj E ≅
          ((schemeRealizationCorePseudofunctor P rank).map g.op.toLoc).toFunctor.obj F :=
  (schemeMapsOverSigmaEquiv (allBaseRealizationIsoScheme P rank E.of F.of) U).trans
    (Equiv.sigmaCongrRight fun g =>
      (allBaseRealizationIsoSchemePoints P rank E.of F.of g).trans
        (coreStructureIsoEquiv (C := allSchemeRealizations P rank U)
          (Core.mk ((allSchemeRealizationPullback P rank g).obj E.of))
          (Core.mk ((allSchemeRealizationPullback P rank g).obj F.of))).symm)

/-- The diagonal's actual test two-fiber over the selected pair. -/
abbrev realizationDiagonalTwoFiber {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) : SchemePF.{u} :=
  twoFiberProduct (diagonal (schemeRealizationCorePseudofunctor P rank))
    (schemePoint (product (schemeRealizationCorePseudofunctor P rank)
      (schemeRealizationCorePseudofunctor P rank)) (E, F))

/-- The actual comma fiber is the discrete family of pullback isomorphisms. -/
def realizationDiagonalFiberEquivalence {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    Fiber (realizationDiagonalTwoFiber P rank E F) U ≌
      Discrete (Σ g : U ⟶ T,
        ((schemeRealizationCorePseudofunctor P rank).map g.op.toLoc).toFunctor.obj E ≅
          ((schemeRealizationCorePseudofunctor P rank).map g.op.toLoc).toFunctor.obj F) :=
  liftedDiagonalCommaEquivalence
    (((schemePoint (product (schemeRealizationCorePseudofunctor P rank)
      (schemeRealizationCorePseudofunctor P rank)) (E, F)).app (.mk (op U))).toFunctor)

/-- The two universal comparison arrows are the identity and the original
universal all-base isomorphism, as one product isomorphism. -/
private def realizationDiagonalUniversalComparison {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) :
    let f := (allBaseRealizationIsoScheme P rank E.of F.of).hom
    let A := ((schemeRealizationCorePseudofunctor P rank).map f.op.toLoc).toFunctor.obj E
    let B := ((schemeRealizationCorePseudofunctor P rank).map f.op.toLoc).toFunctor.obj F
    (A, A) ≅ (A, B) :=
  Iso.prod (Iso.refl _)
    (Core.isoMk
      (C := allSchemeRealizations P rank (allBaseRealizationIsoScheme P rank E.of F.of).left)
      (x := Core.mk ((allSchemeRealizationPullback P rank
        (allBaseRealizationIsoScheme P rank E.of F.of).hom).obj E.of))
      (y := Core.mk ((allSchemeRealizationPullback P rank
        (allBaseRealizationIsoScheme P rank E.of F.of).hom).obj F.of))
      (allBaseRealizationIsoSchemeUniversal P rank E.of F.of))

/-- The universal all-base isomorphism is a genuine point of the actual
iso-comma test fiber, retaining the isomorphism scheme's projection. -/
def realizationDiagonalUniversalPoint {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) :
    Fiber (realizationDiagonalTwoFiber P rank E F)
      (allBaseRealizationIsoScheme P rank E.of F.of).left :=
  ⟨⟨((schemeRealizationCorePseudofunctor P rank).map
      (allBaseRealizationIsoScheme P rank E.of F.of).hom.op.toLoc).toFunctor.obj E,
    ULift.up (Discrete.mk (allBaseRealizationIsoScheme P rank E.of F.of).hom),
    (realizationDiagonalUniversalComparison P rank E F).hom⟩,
    (realizationDiagonalUniversalComparison P rank E F).isIso_hom⟩

/-- The forward comparison is the native point map induced by the
universal comma point, including all its actual pullback comparisons. -/
def realizationDiagonalPointMap {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) :
    (representedScheme (allBaseRealizationIsoScheme P rank E.of F.of).left).StrongTrans
      (realizationDiagonalTwoFiber P rank E F) :=
  schemePoint _ (realizationDiagonalUniversalPoint P rank E F)

/-- Classification of actual points gives the explicit inverse of the
native diagonal comma equivalence on every test scheme. -/
def realizationDiagonalTestEquivalence {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    Fiber (representedScheme (allBaseRealizationIsoScheme P rank E.of F.of).left) U ≌
      Fiber (realizationDiagonalTwoFiber P rank E F) U :=
  liftedClassifierEquivalence (realizationDiagonalPointEquiv P rank E F U)
    (realizationDiagonalFiberEquivalence P rank E F U)

/-- Reading comparison arrows in a core retains their original isomorphisms. -/
private theorem coreComparisonIso_value {C : Type u} [Category.{v} C]
    {A B D : Core C} (a : A ⟶ B) (b : A ⟶ D) :
    ((asIso a).symm ≪≫ asIso b).hom.iso = a.iso.symm ≪≫ b.iso := by
  change (inv a ≫ b).iso = a.iso.symm ≪≫ b.iso
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The first comparison of the pulled-back universal point is the native
positive realization pullback comparison. -/
private theorem realizationDiagonalPointMap_first {T U : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T)
    (h : U ⟶ (allBaseRealizationIsoScheme P rank E.of F.of).left) :
    ((((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor.obj
      (ULift.up (Discrete.mk h))).obj.hom.1).iso =
      (allSchemeRealizationPullbackComp P rank
        (allBaseRealizationIsoScheme P rank E.of F.of).hom h).app E.of := by
  apply Iso.ext
  change 𝟙 _ ≫ (allSchemeRealizationPullback P rank h).map (𝟙 _) ≫
      (𝟙 _ ≫ ((allSchemeRealizationPullbackComp P rank
        (allBaseRealizationIsoScheme P rank E.of F.of).hom h).app E.of).hom) = _
  rw [(allSchemeRealizationPullback P rank h).map_id]
  simp only [Category.id_comp]

/-- The second comparison retains the actual pullback of the universal
isomorphism followed by the original positive pullback comparison. -/
private theorem realizationDiagonalPointMap_second {T U : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T)
    (h : U ⟶ (allBaseRealizationIsoScheme P rank E.of F.of).left) :
    ((((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor.obj
      (ULift.up (Discrete.mk h))).obj.hom.2).iso =
      (allSchemeRealizationPullback P rank h).mapIso
        (allBaseRealizationIsoSchemeUniversal P rank E.of F.of) ≪≫
      (allSchemeRealizationPullbackComp P rank
        (allBaseRealizationIsoScheme P rank E.of F.of).hom h).app F.of := by
  apply Iso.ext
  change 𝟙 _ ≫ (allSchemeRealizationPullback P rank h).map
      (allBaseRealizationIsoSchemeUniversal P rank E.of F.of).hom ≫
      (𝟙 _ ≫ ((allSchemeRealizationPullbackComp P rank
        (allBaseRealizationIsoScheme P rank E.of F.of).hom h).app F.of).hom) = _
  simp only [Category.id_comp, Iso.trans_hom, Functor.mapIso_hom]

/-- Reading the original comma fiber retains its actual comparison arrows. -/
private theorem realizationDiagonalFiberEquivalence_obj {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u})
    (x : Fiber (realizationDiagonalTwoFiber P rank E F) U) :
    (realizationDiagonalFiberEquivalence P rank E F U).functor.obj x =
      Discrete.mk ⟨x.obj.right.down.as,
        (asIso x.obj.hom.1).symm ≪≫ asIso x.obj.hom.2⟩ := rfl

/-- The point classifier retains the actual projection of the supplied test map. -/
private theorem realizationDiagonalPointEquiv_apply {T U : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T)
    (h : U ⟶ (allBaseRealizationIsoScheme P rank E.of F.of).left) :
    realizationDiagonalPointEquiv P rank E F U h =
      ⟨h ≫ (allBaseRealizationIsoScheme P rank E.of F.of).hom,
        Core.isoMk (C := allSchemeRealizations P rank U)
          (x := Core.mk ((allSchemeRealizationPullback P rank
            (h ≫ (allBaseRealizationIsoScheme P rank E.of F.of).hom)).obj E.of))
          (y := Core.mk ((allSchemeRealizationPullback P rank
            (h ≫ (allBaseRealizationIsoScheme P rank E.of F.of).hom)).obj F.of))
          (allBaseRealizationIsoSchemePoints P rank E.of F.of
            (h ≫ (allBaseRealizationIsoScheme P rank E.of F.of).hom) (Over.homMk h rfl))⟩ := rfl

/-- The native point map reads exactly the original all-base classifier
on every test scheme and every test map. -/
theorem realizationDiagonalPointMap_classifies {T U : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T)
    (h : U ⟶ (allBaseRealizationIsoScheme P rank E.of F.of).left) :
    ((realizationDiagonalFiberEquivalence P rank E F U).functor.obj
      (((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor.obj
        (ULift.up (Discrete.mk h)))).as =
      realizationDiagonalPointEquiv P rank E F U h := by
  rw [realizationDiagonalFiberEquivalence_obj, realizationDiagonalPointEquiv_apply]
  refine Sigma.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    apply (coreStructureIsoEquiv _ _).injective
    change ((asIso ((((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor.obj
        (ULift.up (Discrete.mk h))).obj.hom.1)).symm ≪≫
      asIso ((((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor.obj
        (ULift.up (Discrete.mk h))).obj.hom.2)).hom.iso =
      allBaseRealizationIsoSchemePoints P rank E.of F.of
        (h ≫ (allBaseRealizationIsoScheme P rank E.of F.of).hom) (Over.homMk h rfl)
    rw [coreComparisonIso_value, realizationDiagonalPointMap_first,
      realizationDiagonalPointMap_second, allBaseRealizationIsoSchemePoints_universal,
      pullAllBaseRealizationIsoOver_eq]
    unfold allBaseRealizationPullbackOverIso
    simp only [eqToIso_refl, Iso.trans_refl]
    rfl

/-- Lift a comparison of classified values through a fully faithful fiber
functor, retaining the originally specified forward functor. -/
private def compareThroughEquivalence {A B C : Type*}
    [Category A] [Category B] [Category C] (L : A ⥤ B) (e : B ≌ C)
    (K : A ⥤ C) (h : L ⋙ e.functor ≅ K) : L ≅ K ⋙ e.inverse :=
  (e.fullyFaithfulFunctor.whiskeringRight A).preimageIso
    (h ≪≫ Functor.isoWhiskerLeft K e.counitIso.symm ≪≫
      (Functor.associator K e.inverse e.functor).symm)

/-- Equality of object values constructs a natural comparison over
abstract discrete-valued functors, without unfolding their implementations. -/
private def discreteNatIsoOfValues {A : Type*} [Category A] {S : Type*}
    (L M : A ⥤ Discrete S) (h : ∀ a, (L.obj a).as = (M.obj a).as) : L ≅ M :=
  NatIso.ofComponents (fun a => eqToIso (congrArg Discrete.mk (h a)))
    (by intro a b f; exact Subsingleton.elim _ _)

/-- The native universal-point map has exactly the classified values on
objects and all original arrows of every discrete test fiber. -/
private def realizationDiagonalClassifierIso {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    (((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor ⋙
      (realizationDiagonalFiberEquivalence P rank E F U).functor) ≅
    ULift.downFunctor ⋙ (Discrete.equivalence
      (realizationDiagonalPointEquiv P rank E F U)).functor :=
  discreteNatIsoOfValues _ _ (by
    intro a
    rcases a with ⟨⟨h⟩⟩
    exact realizationDiagonalPointMap_classifies P rank (T := T) (U := U) E F h)

/-- The all-base classifier as the actual functor on lifted test maps. -/
private def realizationDiagonalClassifyingFunctor {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    Fiber (representedScheme (allBaseRealizationIsoScheme P rank E.of F.of).left) U ⥤
      Discrete (Σ g : U ⟶ T,
        ((schemeRealizationCorePseudofunctor P rank).map g.op.toLoc).toFunctor.obj E ≅
          ((schemeRealizationCorePseudofunctor P rank).map g.op.toLoc).toFunctor.obj F) :=
  ULift.downFunctor ⋙ (Discrete.equivalence
    (realizationDiagonalPointEquiv P rank E F U)).functor

/-- The whole forward test functor is the classified map followed by the
explicit canonical comma representative. -/
private theorem realizationDiagonalTestEquivalence_functor {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    (realizationDiagonalTestEquivalence P rank E F U).functor =
      realizationDiagonalClassifyingFunctor P rank E F U ⋙
        (realizationDiagonalFiberEquivalence P rank E F U).inverse :=
  liftedClassifierEquivalence_functor (realizationDiagonalPointEquiv P rank E F U)
    (realizationDiagonalFiberEquivalence P rank E F U)

/-- The fiber equivalences use the original native universal-point map
as their forward functor, up to this explicit classified comparison. -/
def realizationDiagonalPointMap_appIso {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) (U : Scheme.{u}) :
    ((realizationDiagonalPointMap P rank E F).app (.mk (op U))).toFunctor ≅
      (realizationDiagonalTestEquivalence P rank E F U).functor := by
  let L := ((realizationDiagonalPointMap P rank (T := T) E F).app (.mk (op U))).toFunctor
  let e := realizationDiagonalFiberEquivalence P rank (T := T) E F U
  let K := realizationDiagonalClassifyingFunctor P rank (T := T) E F U
  have h : L ⋙ e.functor ≅ K := realizationDiagonalClassifierIso P rank (T := T) E F U
  have c : L ≅ K ⋙ e.inverse := compareThroughEquivalence L e K h
  exact c ≪≫ eqToIso (realizationDiagonalTestEquivalence_functor P rank (T := T) E F U).symm

/-- The universal all-base isomorphism represents the entire actual
2-fiber naturally on all test schemes. -/
def realizationDiagonalEquivalence {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) :
    Bicategory.Equivalence
      (representedScheme (allBaseRealizationIsoScheme P rank E.of F.of).left)
      (realizationDiagonalTwoFiber P rank E F) :=
  SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence
    (realizationDiagonalPointMap P rank E F)
    (fun a => realizationDiagonalTestEquivalence P rank E F (unop a.as))
    (fun a => realizationDiagonalPointMap_appIso P rank E F (unop a.as))

/-- Native represented-scheme fibers retain uniqueness of parallel arrows. -/
private theorem diagonalRepresentedHom_ext {T U : Scheme.{u}}
    {a b : Fiber (representedScheme T) U} (f g : a ⟶ b) : f = g :=
  @Subsingleton.elim (a.down ⟶ b.down) inferInstance f g

/-- Maps into a represented discrete target with the same actual values
have a unique invertible comparison; the source maps stay abstract. -/
private def representedTransIsoOfValues {S T : Scheme.{u}}
    (f g : (representedScheme S).StrongTrans (representedScheme T))
    (h : ∀ (U : Scheme.{u}) (a : Fiber (representedScheme S) U),
      (f.app (.mk (op U))).toFunctor.obj a =
        (g.app (.mk (op U))).toFunctor.obj a) : TransIso f g := by
  refine Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (h (unop a.as) x)) (by
        intro x y p
        exact diagonalRepresentedHom_ext (T := T) (U := unop a.as) _ _))) ?_
  intro a b k
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact diagonalRepresentedHom_ext (T := T) (U := unop b.as) _ _

/-- The native forward map preserves the original isomorphism scheme's
projection to T, including its naturality on every test morphism. -/
def realizationDiagonalPointMap_over {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) : TransIso
    (Pseudofunctor.StrongTrans.vcomp (realizationDiagonalPointMap P rank E F)
      (twoFiberProjection₂ (diagonal (schemeRealizationCorePseudofunctor P rank))
        (schemePoint (product (schemeRealizationCorePseudofunctor P rank)
          (schemeRealizationCorePseudofunctor P rank)) (E, F))))
    (representedSchemeMap (allBaseRealizationIsoScheme P rank E.of F.of).hom) :=
  representedTransIsoOfValues _ _ (by
    intro U a
    rcases a with ⟨⟨h⟩⟩
    apply ULift.ext
    apply Discrete.ext
    rfl)

/-- The all-base isomorphism scheme is the actual diagonal test-fiber
representation over its original test scheme. -/
def realizationDiagonalPairRepresentation {T : Scheme.{u}}
    (E F : Fiber (schemeRealizationCorePseudofunctor P rank) T) :
    SchemeRepresentationOver (realizationDiagonalTwoFiber P rank E F)
      (twoFiberProjection₂ (diagonal (schemeRealizationCorePseudofunctor P rank))
        (schemePoint (product (schemeRealizationCorePseudofunctor P rank)
          (schemeRealizationCorePseudofunctor P rank)) (E, F))) where
  total := (allBaseRealizationIsoScheme P rank E.of F.of).left
  projection := (allBaseRealizationIsoScheme P rank E.of F.of).hom
  equivalence := realizationDiagonalEquivalence P rank E F
  over := realizationDiagonalPointMap_over P rank E F

/-- Every pair in the original product fiber has its native all-base
isomorphism-scheme representation, with the prescribed second projection. -/
def realizationDiagonal_representation {T : Scheme.{u}}
    (x : Fiber (product (schemeRealizationCorePseudofunctor P rank)
      (schemeRealizationCorePseudofunctor P rank)) T) :
    SchemeRepresentationOver
      (twoFiberProduct (diagonal (schemeRealizationCorePseudofunctor P rank))
        (schemePoint _ x))
      (twoFiberProjection₂ (diagonal (schemeRealizationCorePseudofunctor P rank))
        (schemePoint _ x)) :=
  realizationDiagonalPairRepresentation P rank x.1 x.2

/-- The realization diagonal is represented by the actual all-base
isomorphism scheme on every test scheme and every pair of realizations. -/
theorem realization_diagonal_representable [Finite sig.SortType] :
    RepresentableBySchemes (diagonal (schemeRealizationCorePseudofunctor P rank)) :=
  fun _ x => ⟨realizationDiagonal_representation P rank x⟩

end
end SHIGURE.RealizationFamilies.Quotient
