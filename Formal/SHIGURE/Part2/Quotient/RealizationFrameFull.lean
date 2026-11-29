import Formal.SHIGURE.Part2.Quotient.RealizationFrameFaithful
import Formal.SHIGURE.Part2.Quotient.QuotientPullbackFunctor
import Formal.SHIGURE.Part2.Quotient.FrameTorsorPullback
import Formal.SHIGURE.Part2.Quotient.BasedPointIsomorphisms
import Formal.SHIGURE.Part2.Quotient.RealizationIsoScheme
import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical

/-! # Fullness of the actual realization frame functor

The primitive coefficient map recovers the realization isomorphism represented
by an equivariant frame-torsor isomorphism. Frames on the simultaneous frame
cover determine compatible points of the actual realization-isomorphism scheme.

## Implementation notes

The frame action is handled on arbitrary frames before specializing to the
selected cover. The original frame functor is retained throughout; only its
quotient-object constructor is opened when reading the native torsor map.
-/


namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- An isomorphism over the coefficient base that preserves the intermediate test map is native over that test. -/
private def nativeIsoOfOverMap {C : Type*} [Category C] {S T : C} (b : T ⟶ S)
    {X Y : Over T} (i : (Over.map b).obj X ≅ (Over.map b).obj Y)
    (over : i.hom.left ≫ Y.hom = X.hom) : X ≅ Y where
  hom := Over.homMk i.hom.left over
  inv := Over.homMk i.inv.left (by
    have hi := congrArg (fun z => z.left) i.inv_hom_id
    change i.inv.left ≫ i.hom.left = 𝟙 Y.left at hi
    rw [← over, ← Category.assoc, hi, Category.id_comp])
  hom_inv_id := Over.OverMorphism.ext (congrArg (fun z => z.left) i.hom_inv_id)
  inv_hom_id := Over.OverMorphism.ext (congrArg (fun z => z.left) i.inv_hom_id)

/-- The native frame-scheme isomorphism underlying an actual quotient arrow. -/
@[irreducible] def quotientFrameIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    frameScheme P rank E ≅ frameScheme P rank F := by
  unfold quotientObjectOfRealization at q
  exact nativeIsoOfOverMap b q.iso.iso q.overTest

/-- The native frame map preserves the original primitive coefficient morphism. -/
theorem quotientFrameIso_coefficient {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    (quotientFrameIso P rank q).hom.left ≫ (frameCoefficientMap P rank F).left =
      (frameCoefficientMap P rank E).left := by
  unfold quotientFrameIso
  unfold quotientObjectOfRealization at q
  exact congrArg (fun z => z.left) q.preservesMap

/-- Transport represented points before specializing their representing equivalences. -/
private def transportPoints {C : Type*} [Category C] {U X Y : C} {A B : Type*}
    (x : (U ⟶ X) ≃ A) (y : (U ⟶ Y) ≃ B) (i : X ≅ Y) : A ≃ B :=
  x.symm.trans ((Iso.homCongr (Iso.refl U) i).trans y)

/-- The abstract represented-point transport is actual postcomposition. -/
private theorem transportPoints_apply {C : Type*} [Category C] {U X Y : C} {A B : Type*}
    (x : (U ⟶ X) ≃ A) (y : (U ⟶ Y) ≃ B) (i : X ≅ Y) (a : A) :
    transportPoints x y i a = y (x.symm a ≫ i.hom) := by
  simp [transportPoints, Iso.homCongr]

/-- The quotient arrow acts on every actual test-scheme frame. -/
@[irreducible] def quotientFrames {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) : Frames P rank E U.hom ≃ Frames P rank F U.hom :=
  transportPoints (framePointOverEquiv P rank E U) (framePointOverEquiv P rank F U)
    (quotientFrameIso P rank q)

/-- Evaluation of the quotient frame map retains the original representing points. -/
theorem quotientFrames_apply {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom) :
    quotientFrames P rank q U a = framePointOverEquiv P rank F U
      ((framePointOverEquiv P rank E U).symm a ≫ (quotientFrameIso P rank q).hom) := by
  unfold quotientFrames
  exact transportPoints_apply _ _ _ _

/-- Reading the primitive maps in a frame agrees with reading them in its quotient image. -/
theorem quotientFrames_basedPoint {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom) :
    basedPoint P rank (basedFrameRealization P rank E U.hom a) =
      basedPoint P rank (basedFrameRealization P rank F U.hom (quotientFrames P rank q U a)) := by
  apply Over.OverMorphism.ext
  let x := (framePointOverEquiv P rank E U).symm a
  have he := frameCoefficientMap_points P rank E U x
  have hf := frameCoefficientMap_points P rank F U (x ≫ (quotientFrameIso P rank q).hom)
  simp only [Over.comp_left, Category.assoc] at hf
  have hq := congrArg (fun z => x.left ≫ z) (quotientFrameIso_coefficient P rank q)
  rw [quotientFrames_apply]
  simpa only [x, Equiv.apply_symm_apply, Over.comp_left, Category.assoc] using
    he.symm.trans (hq.symm.trans hf)

/-- Coefficient preservation supplies an actual marked isomorphism in the selected frames. -/
def quotientLocalMarkedIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom) :
    basedMarkedRealization P rank (basedFrameRealization P rank E U.hom a) ≅
      basedMarkedRealization P rank
        (basedFrameRealization P rank F U.hom (quotientFrames P rank q U a)) :=
  ((basedPoint_eq_iff_nonempty_markedIso P rank
    (basedFrameRealization P rank E U.hom a)
    (basedFrameRealization P rank F U.hom (quotientFrames P rank q U a))).mp
      (quotientFrames_basedPoint P rank q U a)).some

/-- The actual local realization isomorphism recovered from the quotient's coefficient map. -/
def quotientLocalIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom) :
    (schemeRealizationPullback P rank b U.hom).obj E ≅
      (schemeRealizationPullback P rank b U.hom).obj F :=
  basedMarkedIsoRealization P rank
    (basedFrameRealization P rank E U.hom a)
    (basedFrameRealization P rank F U.hom (quotientFrames P rank q U a))
    (quotientLocalMarkedIso P rank q U a)

/-- The recovered local isomorphism sends each selected basis to its actual quotient image. -/
theorem quotientLocalIso_preserves {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom) (s : sig.SortType) :
    (a s).hom ≫ (quotientLocalIso P rank q U a).hom.hom.onSort s =
      (quotientFrames P rank q U a s).hom :=
  basedMarkedIsoRealization_preserves P rank
    (basedFrameRealization P rank E U.hom a)
    (basedFrameRealization P rank F U.hom (quotientFrames P rank q U a))
    (quotientLocalMarkedIso P rank q U a) s


/-- The native isomorphism keeps the original arrow over the coefficient base. -/
private theorem nativeIsoOfOverMap_map_hom {C : Type*} [Category C] {S T : C}
    (b : T ⟶ S) {X Y : Over T} (i : (Over.map b).obj X ≅ (Over.map b).obj Y)
    (over : i.hom.left ≫ Y.hom = X.hom) :
    (Over.map b).map (nativeIsoOfOverMap b i over).hom = i.hom := by
  apply Over.OverMorphism.ext
  rfl

/-- The quotient frame map is equivariant for the actual native frame actions. -/
private def quotientFrameEquivariantIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    EquivariantIso (frameAction P rank E) (frameAction P rank F) where
  iso := quotientFrameIso P rank q
  equivariant := by
    unfold quotientFrameIso
    unfold quotientObjectOfRealization at q
    let i := nativeIsoOfOverMap b q.iso.iso q.overTest
    have hq := q.iso.equivariant
    simp only [RightTorsor.actionOverBase_action] at hq
    exact (EquivariantIso.ofOverOriginalBase b (frameGroup rank) i (by
      rw [nativeIsoOfOverMap_map_hom]
      exact hq)).equivariant

/-- Evaluating the quotient frame map after reading a represented point is postcomposition. -/
theorem quotientFrames_point {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (x : U ⟶ frameScheme P rank E) :
    quotientFrames P rank q U (framePointOverEquiv P rank E U x) =
      framePointOverEquiv P rank F U (x ≫ (quotientFrameIso P rank q).hom) := by
  rw [quotientFrames_apply, Equiv.symm_apply_apply]

/-- An actual quotient arrow commutes with all changes of carrier frames. -/
theorem quotientFrames_actFrames {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom)
    (m : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U.left, ⊤)) :
    quotientFrames P rank q U (actFrames P rank E U.hom a m) =
      actFrames P rank F U.hom (quotientFrames P rank q U a) m := by
  let x := (framePointOverEquiv P rank E U).symm a
  let g := (frameGroupBaseChangePointsMulEquiv rank b U).symm m
  have he : CartesianMonoidalCategory.lift (x ≫ (quotientFrameIso P rank q).hom) g ≫
      (frameAction P rank F).action =
      (CartesianMonoidalCategory.lift x g ≫ (frameAction P rank E).action) ≫
        (quotientFrameIso P rank q).hom := by
    have hq := congrArg (fun z => CartesianMonoidalCategory.lift x g ≫ z)
      (quotientFrameEquivariantIso P rank q).equivariant
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc,
      Category.comp_id] using hq
  rw [frameAction_points, frameAction_points] at he
  have ht := congrArg (framePointOverEquiv P rank F U) he
  simpa only [← quotientFrames_point, framePointAction_frames, x, g,
    Equiv.apply_symm_apply, MulEquiv.apply_symm_apply] using ht.symm

omit [Finite sig.SortType] in
/-- Every other frame is the change of the selected frame by its actual coordinates. -/
private theorem actFrames_coordinates {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (a c : Frames P rank E f) :
    actFrames P rank E f a (frameCoordinates P rank E f a c) = c := by
  apply (frameCoordinates P rank E f a).injective
  exact frameCoordinates_actFrames P rank E f a _

/-- Postcomposition by a pulled-back realization isomorphism on the original carrier frames. -/
private def localFrameImage {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    {f : U ⟶ T}
    (i : (schemeRealizationPullback P rank b f).obj E ≅
      (schemeRealizationPullback P rank b f).obj F) (a : Frames P rank E f) :
    Frames P rank F f := fun s => a s ≪≫ realizationCarrierIso P rank i s

omit [Finite sig.SortType] in
/-- Local postcomposition keeps the actual original carrier maps. -/
private theorem localFrameImage_hom {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    {f : U ⟶ T}
    (i : (schemeRealizationPullback P rank b f).obj E ≅
      (schemeRealizationPullback P rank b f).obj F) (a : Frames P rank E f) (s) :
    (localFrameImage P rank i a s).hom = (a s).hom ≫ i.hom.hom.onSort s := rfl

omit [Finite sig.SortType] in
/-- Local carrier postcomposition commutes with every frame change. -/
private theorem localFrameImage_actFrames {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    {f : U ⟶ T}
    (i : (schemeRealizationPullback P rank b f).obj E ≅
      (schemeRealizationPullback P rank b f).obj F) (a : Frames P rank E f)
    (m : ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤)) :
    localFrameImage P rank i (actFrames P rank E f a m) =
      actFrames P rank F f (localFrameImage P rank i a) m := by
  funext s
  exact Iso.trans_assoc _ _ _

/-- The recovered local isomorphism sends every frame to its actual quotient image. -/
theorem quotientLocalIso_all_frames {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a c : Frames P rank E U.hom) :
    localFrameImage P rank (quotientLocalIso P rank q U a) c = quotientFrames P rank q U c := by
  have ha : localFrameImage P rank (quotientLocalIso P rank q U a) a =
      quotientFrames P rank q U a := by
    funext s
    apply Iso.ext
    exact quotientLocalIso_preserves P rank q U a s
  rw [← actFrames_coordinates P rank E U.hom a c,
    localFrameImage_actFrames, quotientFrames_actFrames, ha]

omit [Finite sig.SortType] in
/-- A single actual carrier frame detects equality of local realization isomorphisms. -/
private theorem localIso_eq_of_frameImage {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    {f : U ⟶ T}
    (i j : (schemeRealizationPullback P rank b f).obj E ≅
      (schemeRealizationPullback P rank b f).obj F) (a : Frames P rank E f)
    (h : localFrameImage P rank i a = localFrameImage P rank j a) : i = j := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  apply (cancel_epi (a s).hom).mp
  exact congrArg (fun z => (z s).hom) h

/-- The actual local isomorphism is independent of the frame used to recover it. -/
theorem quotientLocalIso_independent {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a c : Frames P rank E U.hom) :
    quotientLocalIso P rank q U a = quotientLocalIso P rank q U c := by
  apply localIso_eq_of_frameImage P rank _ _ a
  rw [quotientLocalIso_all_frames, quotientLocalIso_all_frames]


/-- Restriction of a carrier frame retains the actual triangle of a slice test map. -/
private def restrictFrame {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) {U V : Over T} (t : V ⟶ U)
    (a : Frames P rank E U.hom) : Frames P rank E V.hom := fun s =>
  pullFrames P rank E U.hom t.left a s ≪≫
    (Scheme.Modules.pullbackCongr (Over.w t)).app (E.obj.carrier s)

/-- The actual quotient frame map is natural on every slice test. -/
theorem quotientFrames_natural {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    {U V : Over T} (t : V ⟶ U) (a : Frames P rank E U.hom) :
    quotientFrames P rank q V (restrictFrame P rank E t a) =
      restrictFrame P rank F t (quotientFrames P rank q U a) := by
  let x := (framePointOverEquiv P rank E U).symm a
  have he : framePointOverEquiv P rank E V (t ≫ x) = restrictFrame P rank E t a := by
    simpa only [restrictFrame, x, Equiv.apply_symm_apply] using
      framePointOverEquiv_natural P rank E t x
  have hf := framePointOverEquiv_natural P rank F t (x ≫ (quotientFrameIso P rank q).hom)
  change framePointOverEquiv P rank F V (t ≫ (x ≫ (quotientFrameIso P rank q).hom)) =
    restrictFrame P rank F t
      (framePointOverEquiv P rank F U (x ≫ (quotientFrameIso P rank q).hom)) at hf
  rw [← he, quotientFrames_apply, Equiv.symm_apply_apply, quotientFrames_apply]
  simpa only [Category.assoc, x] using hf

/-- Canonical conjugation of a functor map is its target functor map. -/
private theorem conjugate_map {C D : Type*} [Category C] [Category D]
    {L R : C ⥤ D} (e : L ≅ R) {M N : C} (m : M ⟶ N) :
    e.inv.app M ≫ L.map m ≫ e.hom.app N = R.map m := by
  rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]

omit [Finite sig.SortType] in
/-- Two successive canonical comparisons normalize an abstract functor map. -/
private theorem conjugate_map_twice {C D : Type*} [Category C] [Category D]
    {L M N : C ⥤ D} (e : L ≅ M) (d : M ≅ N) {A B : C} (f : A ⟶ B) :
    d.inv.app A ≫ (e.inv.app A ≫ L.map f ≫ e.hom.app B) ≫ d.hom.app B = N.map f := by
  rw [conjugate_map e, conjugate_map d]

/-- The actual pullback of a global module map has the original slice restriction formula. -/
private theorem homMapPullbackOver_map {T U V : Scheme.{u}}
    {f : U ⟶ T} {g : V ⟶ T} (t : Over.mk g ⟶ Over.mk f)
    {M N : T.Modules} (m : M ⟶ N) :
    MinimalScheme.homMapPullbackOver t ((Scheme.Modules.pullback f).map m) =
      (Scheme.Modules.pullback g).map m := by
  exact conjugate_map_twice (Scheme.Modules.pullbackComp t.left f)
    (Scheme.Modules.pullbackCongr (Over.w t)) m

omit [Finite sig.SortType] in
/-- Pulling back an actual global realization isomorphism agrees with represented slice restriction. -/
private theorem pullRealizationIsoOver_mapIso {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (i : E ≅ F) {f : U ⟶ T} {g : V ⟶ T} (t : Over.mk g ⟶ Over.mk f) :
    pullRealizationIsoOver P rank E F t ((schemeRealizationPullback P rank b f).mapIso i) =
      (schemeRealizationPullback P rank b g).mapIso i := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullRealizationIsoOver_onSort]
  exact homMapPullbackOver_map t (i.hom.hom.onSort s)

/-- Two successive canonical comparisons preserve the exact image of an abstract basis. -/
private theorem transported_basis_preserves {C D : Type*} [Category C] [Category D]
    (L : C ⥤ D) {K A B : C} {K' A₀ A' B₀ B' : D}
    (source : K' ≅ L.obj K) (left : L.obj A ≅ A₀) (left' : A₀ ≅ A')
    (right : L.obj B ≅ B₀) (right' : B₀ ≅ B')
    (a : K ≅ A) (c : K ≅ B) (m : A ⟶ B) (h : a.hom ≫ m = c.hom) :
    ((source ≪≫ L.mapIso a ≪≫ left) ≪≫ left').hom ≫
        (left'.inv ≫ (left.inv ≫ L.map m ≫ right.hom) ≫ right'.hom) =
      ((source ≪≫ L.mapIso c ≪≫ right) ≪≫ right').hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← L.map_comp_assoc, h]

/-- Restriction of an arbitrary free module basis along a slice triangle. -/
private def restrictModuleFrame {T U V : Scheme.{u}} {f : U ⟶ T} {g : V ⟶ T}
    (t : Over.mk g ⟶ Over.mk f) (M : T.Modules) (n : ℕ)
    (a : Marked.freeModuleSheaf U n ≅ (Scheme.Modules.pullback f).obj M) :
    Marked.freeModuleSheaf V n ≅ (Scheme.Modules.pullback g).obj M :=
  ((freeModuleSheafPullbackIso t.left n).symm ≪≫ (Scheme.Modules.pullback t.left).mapIso a ≪≫
    (Scheme.Modules.pullbackComp t.left f).app M) ≪≫
      (Scheme.Modules.pullbackCongr (Over.w t)).app M

/-- Restriction of a module frame preserves the original frame comparison. -/
private theorem restrictModuleFrame_preserves {T U V : Scheme.{u}}
    {f : U ⟶ T} {g : V ⟶ T} (t : Over.mk g ⟶ Over.mk f) {M N : T.Modules} (n : ℕ)
    (a : Marked.freeModuleSheaf U n ≅ (Scheme.Modules.pullback f).obj M)
    (c : Marked.freeModuleSheaf U n ≅ (Scheme.Modules.pullback f).obj N)
    (m : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    (h : a.hom ≫ m = c.hom) :
    (restrictModuleFrame t M n a).hom ≫ MinimalScheme.homMapPullbackOver t m =
      (restrictModuleFrame t N n c).hom := by
  exact transported_basis_preserves (Scheme.Modules.pullback t.left)
    (freeModuleSheafPullbackIso t.left n).symm
    ((Scheme.Modules.pullbackComp t.left f).app M)
    ((Scheme.Modules.pullbackCongr (Over.w t)).app M)
    ((Scheme.Modules.pullbackComp t.left f).app N)
    ((Scheme.Modules.pullbackCongr (Over.w t)).app N) a c m h


omit [Finite sig.SortType] in
/-- Slice pullback retains the actual equality expressing preservation of a carrier basis. -/
private theorem restrictFrame_preserves {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    {U V : Over T} (t : V ⟶ U)
    (i : (schemeRealizationPullback P rank b U.hom).obj E ≅
      (schemeRealizationPullback P rank b U.hom).obj F)
    (a : Frames P rank E U.hom) (c : Frames P rank F U.hom)
    (h : ∀ s, (a s).hom ≫ i.hom.hom.onSort s = (c s).hom) (s : sig.SortType) :
    (restrictFrame P rank E t a s).hom ≫
      (pullRealizationIsoOver P rank E F (Over.homMk t.left (Over.w t)) i).hom.hom.onSort s =
        (restrictFrame P rank F t c s).hom := by
  rw [pullRealizationIsoOver_onSort]
  exact restrictModuleFrame_preserves (Over.homMk t.left (Over.w t)) (rank s)
    (a s) (c s) (i.hom.hom.onSort s) (h s)

/-- The recovered local isomorphisms are natural before any chosen cover is introduced. -/
theorem quotientLocalIso_natural {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    {U V : Over T} (t : V ⟶ U) (a : Frames P rank E U.hom) :
    pullRealizationIsoOver P rank E F (Over.homMk t.left (Over.w t))
      (quotientLocalIso P rank q U a) =
        quotientLocalIso P rank q V (restrictFrame P rank E t a) := by
  apply localIso_eq_of_frameImage P rank _ _ (restrictFrame P rank E t a)
  funext s
  apply Iso.ext
  rw [localFrameImage_hom, localFrameImage_hom]
  rw [restrictFrame_preserves P rank t (quotientLocalIso P rank q U a) a
    (quotientFrames P rank q U a) (quotientLocalIso_preserves P rank q U a)]
  rw [quotientLocalIso_preserves]
  exact congrArg (fun z => (z s).hom) (quotientFrames_natural P rank q t a).symm


/-- The local recovered isomorphism is an actual point of the isomorphism scheme. -/
private def quotientLocalPoint {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a : Frames P rank E U.hom) : U ⟶ realizationIsoScheme P rank E F :=
  (realizationIsoSchemePoints P rank E F U.hom).symm (quotientLocalIso P rank q U a)

/-- The local point recovered from a quotient arrow is natural in the test object. -/
private theorem quotientLocalPoint_natural {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    {U V : Over T} (t : V ⟶ U) (a : Frames P rank E U.hom) :
    t ≫ quotientLocalPoint P rank q U a =
      quotientLocalPoint P rank q V (restrictFrame P rank E t a) := by
  dsimp only [quotientLocalPoint]
  rw [← realizationIsoSchemePoints_symm_natural]
  apply congrArg
  have ht : (Over.homMk t.left (Over.w t) : V ⟶ U) = t := by
    apply Over.OverMorphism.ext
    rfl
  simpa only [ht] using quotientLocalIso_natural P rank q t a

/-- The local recovered point is independent of the chosen trivialization chart. -/
private theorem quotientLocalPoint_independent {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (U : Over T) (a c : Frames P rank E U.hom) :
    quotientLocalPoint P rank q U a = quotientLocalPoint P rank q U c :=
  congrArg (realizationIsoSchemePoints P rank E F U.hom).symm
    (quotientLocalIso_independent P rank q U a c)

/-- The recovered local points agree on every overlap of the actual frame cover. -/
private theorem quotientLocalPoint_compatible {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    let C := frameTrivializingCover P rank E
    ∀ i j, pullback.fst (C.f i) (C.f j) ≫
        (quotientLocalPoint P rank q (Over.mk (C.f i)) (frameTrivialization P rank E i)).left =
      pullback.snd (C.f i) (C.f j) ≫
        (quotientLocalPoint P rank q (Over.mk (C.f j)) (frameTrivialization P rank E j)).left := by
  intro C i j
  let V : Over T := Over.mk (pullback.fst (C.f i) (C.f j) ≫ C.f i)
  let ti : V ⟶ Over.mk (C.f i) := Over.homMk (pullback.fst _ _) rfl
  let tj : V ⟶ Over.mk (C.f j) := Over.homMk (pullback.snd _ _) (pullback.condition).symm
  have hi := quotientLocalPoint_natural P rank q ti (frameTrivialization P rank E i)
  have hj := quotientLocalPoint_natural P rank q tj (frameTrivialization P rank E j)
  have hh := quotientLocalPoint_independent P rank q V
    (restrictFrame P rank E ti (frameTrivialization P rank E i))
    (restrictFrame P rank E tj (frameTrivialization P rank E j))
  exact congrArg (fun z => z.left) (hi.trans (hh.trans hj.symm))

/-- Glue slice-valued points before specializing the target parameter scheme. -/
private def glueSlicePoints {T : Scheme.{u}} (C : T.OpenCover) (I : Over T)
    (m : ∀ i, Over.mk (C.f i) ⟶ I)
    (h : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ (m i).left =
      pullback.snd (C.f i) (C.f j) ≫ (m j).left) : Over.mk (𝟙 T) ⟶ I := by
  refine Over.homMk (C.glueMorphisms (fun i => (m i).left) h) ?_
  apply C.hom_ext
  intro i
  rw [← Category.assoc, C.ι_glueMorphisms]
  change (m i).left ≫ I.hom = C.f i ≫ 𝟙 T
  rw [Category.comp_id]
  exact Over.w (m i)

/-- Gluing points in the slice commutes with restriction to a chart. -/
private theorem glueSlicePoints_restrict {T : Scheme.{u}} (C : T.OpenCover) (I : Over T)
    (m : ∀ i, Over.mk (C.f i) ⟶ I)
    (h : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ (m i).left =
      pullback.snd (C.f i) (C.f j) ≫ (m j).left) (i : C.I₀) :
    (Over.homMk (C.f i) (Category.comp_id _) : Over.mk (C.f i) ⟶ Over.mk (𝟙 T)) ≫
      glueSlicePoints C I m h = m i := by
  apply Over.OverMorphism.ext
  change C.f i ≫ C.glueMorphisms (fun j => (m j).left) h = (m i).left
  exact C.ι_glueMorphisms (fun j => (m j).left) h i

/-- Compatible local isomorphisms give a genuine global point, using the actual open cover. -/
private def quotientGlobalPoint {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    Over.mk (𝟙 T) ⟶ realizationIsoScheme P rank E F :=
  glueSlicePoints (frameTrivializingCover P rank E) (realizationIsoScheme P rank E F)
    (fun i => quotientLocalPoint P rank q
      (Over.mk ((frameTrivializingCover P rank E).f i)) (frameTrivialization P rank E i))
    (quotientLocalPoint_compatible P rank q)

/-- The recovered global quotient point restricts to the original local point. -/
private theorem quotientGlobalPoint_restrict {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (i : T) :
    let C := frameTrivializingCover P rank E
    (Over.homMk (C.f i) (Category.comp_id _) : Over.mk (C.f i) ⟶ Over.mk (𝟙 T)) ≫
        quotientGlobalPoint P rank q =
      quotientLocalPoint P rank q (Over.mk (C.f i)) (frameTrivialization P rank E i) := by
  apply Over.OverMorphism.ext
  exact congrArg (fun z => z.left)
    (glueSlicePoints_restrict (frameTrivializingCover P rank E)
      (realizationIsoScheme P rank E F)
      (fun j => quotientLocalPoint P rank q
        (Over.mk ((frameTrivializingCover P rank E).f j)) (frameTrivialization P rank E j))
      (quotientLocalPoint_compatible P rank q) i)


omit [Finite sig.SortType] in
/-- Identity pullback is an equivalence, with the actual pullback unit. -/
private theorem pullbackId_isEquivalence {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) :
    (schemeRealizationPullback P rank b (𝟙 T)).IsEquivalence := by
  let L := schemeRealizationPullback P rank b (𝟙 T)
  let R := (schemeRealizationBaseMapCongr P rank (Category.id_comp b)).functor
  haveI : (L ⋙ R).IsEquivalence :=
    Functor.isEquivalence_of_iso (schemeRealizationPullbackId P rank b).symm
  exact Functor.isEquivalence_of_comp_right L R

/-- The genuine global point recovers a realization isomorphism over its fixed base. -/
private def quotientRecoveredIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) : E ≅ F := by
  haveI := pullbackId_isEquivalence P rank b
  exact (schemeRealizationPullback P rank b (𝟙 T)).preimageIso
    (realizationIsoSchemePoints P rank E F (𝟙 T) (quotientGlobalPoint P rank q))

/-- Read the recovered realization isomorphism on the identity test scheme. -/
private theorem quotientRecoveredIso_id {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    (schemeRealizationPullback P rank b (𝟙 T)).mapIso (quotientRecoveredIso P rank q) =
      realizationIsoSchemePoints P rank E F (𝟙 T) (quotientGlobalPoint P rank q) := by
  haveI := pullbackId_isEquivalence P rank b
  apply Iso.ext
  exact (schemeRealizationPullback P rank b (𝟙 T)).map_preimage _

/-- The unique slice map into the identity test. -/
private def identityTestMap {C : Type*} [Category C] {T : C} (U : Over T) :
    U ⟶ Over.mk (𝟙 T) := Over.homMk U.hom (Category.comp_id _)

/-- Naturality determines a test map from its value on the identity. -/
private theorem identityTestMap_natural {C : Type*} [Category C] {T : C}
    {U V : Over T} (t : V ⟶ U) : t ≫ identityTestMap U = identityTestMap V :=
  Over.OverMorphism.ext (Over.w t)

/-- The recovered realization isomorphism induces the original quotient arrow on points. -/
private theorem quotientRecoveredIso_points {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (f : U ⟶ T) :
    (schemeRealizationPullback P rank b f).mapIso (quotientRecoveredIso P rank q) =
      realizationIsoSchemePoints P rank E F f
        (identityTestMap (Over.mk f) ≫ quotientGlobalPoint P rank q) := by
  rw [realizationIsoSchemePoints_natural, ← quotientRecoveredIso_id,
    pullRealizationIsoOver_mapIso]

/-- Every further test on a frame chart reads the recovered global point as its actual local point. -/
private theorem quotientGlobalPoint_local {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (i : T) {U : Over T}
    (t : U ⟶ Over.mk ((frameTrivializingCover P rank E).f i))
    (a : Frames P rank E U.hom) :
    identityTestMap U ≫ quotientGlobalPoint P rank q = quotientLocalPoint P rank q U a := by
  rw [← identityTestMap_natural t, Category.assoc]
  have hr := quotientGlobalPoint_restrict P rank q i
  change identityTestMap (Over.mk ((frameTrivializingCover P rank E).f i)) ≫
    quotientGlobalPoint P rank q = _ at hr
  rw [hr, quotientLocalPoint_natural]
  exact quotientLocalPoint_independent P rank q U _ a

/-- On every test of a frame chart the recovered global isomorphism is the locally reconstructed one. -/
private theorem quotientRecoveredIso_local {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F)
    (i : T) {U : Over T}
    (t : U ⟶ Over.mk ((frameTrivializingCover P rank E).f i))
    (a : Frames P rank E U.hom) :
    (schemeRealizationPullback P rank b U.hom).mapIso (quotientRecoveredIso P rank q) =
      quotientLocalIso P rank q U a := by
  rw [quotientRecoveredIso_points]
  change realizationIsoSchemePoints P rank E F U.hom
    (identityTestMap U ≫ quotientGlobalPoint P rank q) = _
  rw [quotientGlobalPoint_local P rank q i t a]
  exact Equiv.apply_symm_apply _ _


omit [Finite sig.SortType] in
/-- Actual global frame postcomposition is the carrier action of the actual realization pullback. -/
private theorem mapFrames_eq_localFrameImage {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (i : E ≅ F) (f : U ⟶ T) (a : Frames P rank E f) :
    mapFrames P rank i f a =
      localFrameImage P rank ((schemeRealizationPullback P rank b f).mapIso i) a := by
  funext s
  apply Iso.ext
  rfl

/-- The recovered isomorphism induces precisely the original native frame morphism. -/
private theorem quotientRecoveredIso_frameHom {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    (frameSchemeIsoOfRealizationIso P rank (quotientRecoveredIso P rank q)).hom =
      (quotientFrameIso P rank q).hom := by
  apply Over.OverMorphism.ext
  let C := frameTrivializingCover P rank E
  let D : Scheme.OpenCover (frameScheme P rank E).left :=
    C.pullback₁ (frameScheme P rank E).hom
  apply D.hom_ext
  intro i
  let U : Over T := Over.mk (D.f i ≫ (frameScheme P rank E).hom)
  let x : U ⟶ frameScheme P rank E := Over.homMk (D.f i) rfl
  let t : U ⟶ Over.mk (C.f i) := Over.homMk
    (pullback.snd (frameScheme P rank E).hom (C.f i))
    (pullback.condition).symm
  have hs : x ≫ (frameSchemeIsoOfRealizationIso P rank (quotientRecoveredIso P rank q)).hom =
      x ≫ (quotientFrameIso P rank q).hom := by
    apply (framePointOverEquiv P rank F U).injective
    rw [frameSchemeIsoOfRealizationIso_points, mapFrames_eq_localFrameImage,
      quotientRecoveredIso_local P rank q i t (framePointOverEquiv P rank E U x),
      quotientLocalIso_all_frames, quotientFrames_point]
  exact congrArg (fun z => z.left) hs

/-- The recovered frame isomorphism has the original underlying morphism after transport. -/
private theorem quotientFrameIso_hom_heq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    HEq (quotientFrameIso P rank q).hom.left q.iso.iso.hom.left := by
  unfold quotientFrameIso
  unfold quotientObjectOfRealization at q ⊢
  rfl

/-- Fullness on the original fixed-base realization category, with the actual frame functor map. -/
theorem exists_realizationIso_of_quotientHom {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E F : SchemeRealization P rank b)
    (q : quotientObjectOfRealization P rank E ⟶ quotientObjectOfRealization P rank F) :
    ∃ e : E ≅ F,
      (realizationFrameFunctor P rank T).map (realizationCoreHom P rank e) = q := by
  refine ⟨quotientRecoveredIso P rank q, ?_⟩
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  have hm := realizationFrameFunctor_map_core_hom_heq P rank (quotientRecoveredIso P rank q)
  have hn := congr_arg_heq (fun z => z.left) (quotientRecoveredIso_frameHom P rank q)
  exact eq_of_heq (hm.trans (hn.trans (quotientFrameIso_hom_heq P rank q)))

/-- The actual realization frame functor is full on all test schemes and original base maps. -/
instance realizationFrameFunctor_full (T : Scheme.{u}) :
    (realizationFrameFunctor P rank T).Full where
  map_surjective := by
    intro X Y q
    rcases X with ⟨⟨⟨⟨b⟩, A⟩, hA⟩⟩
    rcases Y with ⟨⟨⟨⟨c⟩, B⟩, hB⟩⟩
    let E0 : SchemeRealization P rank b := ⟨A, hA⟩
    let F0 : SchemeRealization P rank c := ⟨B, hB⟩
    have hb : b = c := by
      simpa only [realizationFrameFunctor_obj, quotientObjectOfRealization_base] using q.base_eq
    subst c
    obtain ⟨e, he⟩ := exists_realizationIso_of_quotientHom P rank E0 F0 q
    exact ⟨realizationCoreHom P rank e, he⟩

end
end SHIGURE.RealizationFamilies.Quotient
