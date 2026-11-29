import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Quotient.QuotientPullbackFunctor
import Formal.SHIGURE.Part2.Quotient.RealizationFrameFunctor
import Formal.SHIGURE.Part2.Quotient.FrameTorsorCoherence

/-! # The natural frame-torsor transformation

Actual frame torsors and their coefficient maps commute with every scheme pullback.
The native frame comparisons prove the unit and composition coherence.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory Pseudofunctor.StrongTrans

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- Embed a fixed-base realization into the actual all-scheme core
fiber without choosing an affine presentation or a carrier basis. -/
def realizationFiberObject {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Fiber (schemeRealizationCorePseudofunctor P rank) T :=
  ⟨⟨(⟨b⟩, E.obj), E.property⟩⟩

/-- The frame construction retains its total scheme over the test scheme. -/
private theorem quotientFrame_total {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (quotientObjectOfRealization P rank E).torsor.total = frameScheme P rank E := by
  unfold quotientObjectOfRealization
  rfl

/-- Iso formation is checked on abstract quotient objects before specialization. -/
private def quotientIsoOfArrow {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (A B : QuotientObject action T) (h : A ⟶ B) : A ≅ B :=
  asIso h

/-- The actual native torsor comparison induces the quotient pullback comparison. -/
private def quotientFramePullbackIso {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (f : U ⟶ T) :
    @CategoryTheory.Iso (QuotientObject (basedAction P rank) U)
      (QuotientObject.category (basedAction P rank) U)
      (quotientObjectOfRealization P rank (T := U) (b := f ≫ b)
        ((schemeRealizationPullback P rank b f).obj E))
      ((quotientPullback (basedAction P rank) f).obj
        (quotientObjectOfRealization P rank (T := T) (b := b) E)) := by
  let A : QuotientObject (basedAction P rank) U :=
    quotientObjectOfRealization P rank (T := U) (b := f ≫ b)
      ((schemeRealizationPullback P rank b f).obj E)
  let B : QuotientObject (basedAction P rank) U :=
    (quotientPullback (basedAction P rank) f).obj
      (quotientObjectOfRealization P rank (T := T) (b := b) E)
  let ti := frameTorsorPullbackIso P rank E f
  let es : EquivariantIso A.torsor.actionOverBase B.torsor.actionOverBase := by
    dsimp only [A, B, quotientPullback, QuotientObject.baseChange, quotientObjectOfRealization]
    unfold RightTorsor.actionOverBase quotientObjectOfRealization
    exact EquivariantIso.overOriginalBase (f ≫ b) (frameGroup rank) ti
  have hb : A.base = B.base := by
    dsimp only [A, B, quotientPullback, QuotientObject.baseChange]
    rw [quotientObjectOfRealization_base, quotientObjectOfRealization_base]
  have ht : es.iso.hom.left ≫ B.torsor.total.hom = A.torsor.total.hom := by
    dsimp only [es, A, B, quotientPullback, QuotientObject.baseChange,
      EquivariantIso.overOriginalBase]
    unfold quotientObjectOfRealization
    exact Over.w ti.iso.hom
  have hm : es.iso.hom ≫ B.map = A.map := by
    dsimp only [es, A, B, quotientPullback, QuotientObject.baseChange,
      EquivariantIso.overOriginalBase]
    unfold quotientObjectOfRealization
    exact frameSchemePullbackIso_coefficient P rank E f
  let h : A ⟶ B := ⟨hb, es, ht, hm⟩
  exact quotientIsoOfArrow A B h

omit [Finite sig.SortType] in
/-- Reading actual pulled-back points also commutes with maps of relative schemes. -/
private theorem schemeOverBaseChangePoints_map {S T : Scheme.{u}} {X Y : Over S}
    (f : T ⟶ S) (e : X ⟶ Y) (V : Over T) (x : V ⟶ schemeOverBaseChange X f) :
    schemeOverBaseChangePoints Y f V (x ≫ (Over.pullback f).map e) =
      schemeOverBaseChangePoints X f V x ≫ e := by
  apply Over.OverMorphism.ext
  change (x.left ≫ pullback.lift (pullback.fst X.hom f ≫ e.left)
      (pullback.snd X.hom f) _) ≫ pullback.fst Y.hom f = _
  simp only [Category.assoc, pullback.lift_fst]
  rfl

/-- Frame base change is natural in actual realization isomorphisms. -/
private theorem frameSchemePullbackIso_natural {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {E F : SchemeRealization P rank b}
    (e : E ≅ F) (f : U ⟶ T) :
    (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullback P rank b f).mapIso e)).hom ≫
        (frameSchemePullbackIso P rank F f).hom =
      (frameSchemePullbackIso P rank E f).hom ≫
        (Over.pullback f).map (frameSchemeIsoOfRealizationIso P rank e).hom := by
  let V := frameScheme P rank ((schemeRealizationPullback P rank b f).obj E)
  apply (schemeOverBaseChangePoints (frameScheme P rank F) f V).injective
  apply (framePointOverEquiv P rank F ((Over.map f).obj V)).injective
  rw [frameSchemePullbackIso_points, schemeOverBaseChangePoints_map,
    frameSchemeIsoOfRealizationIso_points]
  have he := frameSchemeIsoOfRealizationIso_points P rank
    ((schemeRealizationPullback P rank b f).mapIso e) V (𝟙 _)
  rw [Category.id_comp] at he
  have hE := frameSchemePullbackIso_points P rank E f V (𝟙 _)
  rw [Category.id_comp] at hE
  rw [he, hE]
  exact pullbackFramesEquiv_mapFrames P rank e f V _

/-- The component retains the native frame pullback map. -/
private theorem quotientFramePullbackIso_hom_heq {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (f : U ⟶ T) :
    HEq (quotientFramePullbackIso P rank E f).hom.iso.iso.hom.left
      (frameSchemePullbackIso P rank E f).hom.left := by
  unfold quotientFramePullbackIso quotientIsoOfArrow quotientObjectOfRealization
  rfl

/-- The frame comparison is a natural isomorphism on the actual all-base core. -/
private def realizationFrameNaturality {T U : Scheme.{u}} (f : U ⟶ T) :
    (allSchemeRealizationPullback P rank f).core ⋙ realizationFrameFunctor P rank U ≅
      realizationFrameFunctor P rank T ⋙ quotientPullback (basedAction P rank) f := by
  refine NatIso.ofComponents (fun E =>
    quotientFramePullbackIso P rank ⟨E.of.obj.2, E.of.property⟩ f) ?_
  intro E F e
  rcases E with ⟨⟨⟨⟨b⟩, A⟩, hA⟩⟩
  rcases F with ⟨⟨⟨⟨c⟩, B⟩, hB⟩⟩
  have hb : b = c := Discrete.eq_of_hom e.iso.hom.hom.1
  subst c
  let E0 : SchemeRealization P rank b := ⟨A, hA⟩
  let F0 : SchemeRealization P rank b := ⟨B, hB⟩
  let i : E0 ≅ F0 := ObjectProperty.isoMk _ {
    hom := e.iso.hom.hom.2
    inv := e.iso.inv.hom.2
    hom_inv_id := congrArg (fun m => m.hom.2) e.iso.hom_inv_id
    inv_hom_id := congrArg (fun m => m.hom.2) e.iso.inv_hom_id }
  have he : e = realizationCoreHom P rank i := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  rw [he]
  dsimp only [CategoryTheory.Functor.comp_map]
  rw [realizationCoreHom_pullback]
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  change
    ((realizationFrameFunctor P rank U).map
      (realizationCoreHom P rank ((schemeRealizationPullback P rank b f).mapIso i))).iso.iso.hom.left ≫
      (quotientFramePullbackIso P rank F0 f).hom.iso.iso.hom.left =
    (quotientFramePullbackIso P rank E0 f).hom.iso.iso.hom.left ≫
      (((realizationFrameFunctor P rank T).map (realizationCoreHom P rank i)).baseChange f).iso.iso.hom.left
  have hm := realizationFrameFunctor_map_core_hom_heq P rank
    ((schemeRealizationPullback P rank b f).mapIso i)
  have hE := quotientFramePullbackIso_hom_heq P rank E0 f
  have hF := quotientFramePullbackIso_hom_heq P rank F0 f
  have hi := realizationFrameFunctor_map_core_hom_heq P rank i
  with_unfolding_all
    have hm' : ((realizationFrameFunctor P rank U).map
        (realizationCoreHom P rank ((schemeRealizationPullback P rank b f).mapIso i))).iso.iso.hom.left =
      (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullback P rank b f).mapIso i)).hom.left :=
      eq_of_heq hm
  with_unfolding_all
    have hE' : (quotientFramePullbackIso P rank E0 f).hom.iso.iso.hom.left =
      (frameSchemePullbackIso P rank E0 f).hom.left := eq_of_heq hE
  with_unfolding_all
    have hF' : (quotientFramePullbackIso P rank F0 f).hom.iso.iso.hom.left =
      (frameSchemePullbackIso P rank F0 f).hom.left := eq_of_heq hF
  with_unfolding_all
    have hi' : ((realizationFrameFunctor P rank T).map (realizationCoreHom P rank i)).iso.iso.hom.left =
      (frameSchemeIsoOfRealizationIso P rank i).hom.left := eq_of_heq hi
  with_unfolding_all
    have hpull : (((realizationFrameFunctor P rank T).map
        (realizationCoreHom P rank i)).baseChange f).iso.iso.hom.left =
      ((Over.pullback f).map (frameSchemeIsoOfRealizationIso P rank i).hom).left := by
      let m : pullback (frameScheme P rank E0).hom f ⟶
          pullback (frameScheme P rank F0).hom f :=
        (((realizationFrameFunctor P rank T).map
          (realizationCoreHom P rank i)).baseChange f).iso.iso.hom.left
      let j : (frameScheme P rank E0).left ⟶ (frameScheme P rank F0).left :=
        ((realizationFrameFunctor P rank T).map (realizationCoreHom P rank i)).iso.iso.hom.left
      have hj : j = (frameSchemeIsoOfRealizationIso P rank i).hom.left := hi'
      have hfst : m ≫ pullback.fst (frameScheme P rank F0).hom f =
          pullback.fst (frameScheme P rank E0).hom f ≫ j :=
        ((realizationFrameFunctor P rank T).map (realizationCoreHom P rank i)).baseChange_fst f
      have hsnd : m ≫ pullback.snd (frameScheme P rank F0).hom f =
          pullback.snd (frameScheme P rank E0).hom f :=
        (((realizationFrameFunctor P rank T).map
          (realizationCoreHom P rank i)).baseChange f).overTest
      change m = ((Over.pullback f).map (frameSchemeIsoOfRealizationIso P rank i).hom).left
      apply pullback.hom_ext (f := (frameScheme P rank F0).hom) (g := f)
      · simpa only [hj, Over.pullback_map_left, pullback.lift_fst] using hfst
      · simpa only [Over.pullback_map_left, pullback.lift_snd] using hsnd
  rw [hm', hE', hF', hpull]
  with_unfolding_all
    exact congrArg (fun m => m.left) (frameSchemePullbackIso_natural P rank i f)


/-- Equality of coefficient maps gives the original identity carrier map in the core. -/
private def realizationCoreBaseCongrHom {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c) (E : SchemeRealization P rank b) :
    realizationCoreObject P rank E ⟶
      realizationCoreObject P rank ((schemeRealizationBaseMapCongr P rank h).functor.obj E) := by
  subst c
  exact 𝟙 _

omit [Finite sig.SortType] in
/-- Reading this raw core transport is the ordinary forgetful comparison. -/
private theorem realizationCoreBaseCongrHom_onSort {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c) (E : SchemeRealization P rank b)
    (s : sig.SortType) :
    (realizationCoreBaseCongrHom P rank h E).iso.hom.hom.2.onSort s =
      ((schemeRealizationBaseMapCongrForgetIso P rank h).app E).inv.onSort s := by
  subst c
  rfl

/-- The actual frame functor retains the coefficient-map transport. -/
private theorem realizationCoreBaseCongrHom_frame_heq {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c) (E : SchemeRealization P rank b) :
    HEq ((realizationFrameFunctor P rank T).map
      (realizationCoreBaseCongrHom P rank h E)).iso.iso.hom.left
      (frameSchemeBaseMapCongrIso P rank h E).hom.left := by
  subst c
  dsimp only [realizationCoreBaseCongrHom]
  rw [CategoryTheory.Functor.map_id]
  with_unfolding_all rfl

omit [Finite sig.SortType] in
/-- The realized unit reads the canonical module pullback unit. -/
private theorem realizationCorePullbackId_onSort {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (E : SchemeRealization P rank b) (s : sig.SortType) :
    ((schemeRealizationBaseMapCongrForgetIso P rank (Category.id_comp b)).app
      ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).inv.onSort s ≫
      ((schemeRealizationPullbackId P rank b).app E).hom.hom.onSort s =
    (Scheme.Modules.pullbackId T).hom.app (E.obj.carrier s) := by
  let C := (schemeRealizationBaseMapCongrForgetIso P rank (Category.id_comp b)).app
    ((schemeRealizationPullback P rank b (𝟙 T)).obj E)
  change C.inv.onSort s ≫ (C.hom.onSort s ≫
    (Scheme.Modules.pullbackId T).hom.app (E.obj.carrier s)) = _
  have h := congrArg (fun m => SchemeTensorStructure.Hom.onSort m s) C.inv_hom_id
  change C.inv.onSort s ≫ C.hom.onSort s = 𝟙 _ at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _))

omit [Finite sig.SortType] in
/-- The realized composition reads the canonical module comparison. -/
private theorem realizationCorePullbackComp_onSort {T U V : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) (s : sig.SortType) :
    ((schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm).app
      ((schemeRealizationPullback P rank (f ≫ b) g).obj
        ((schemeRealizationPullback P rank b f).obj E))).inv.onSort s ≫
      ((schemeRealizationPullbackComp P rank b f g).app E).hom.hom.onSort s =
    (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s) := by
  let C := (schemeRealizationBaseMapCongrForgetIso P rank (Category.assoc g f b).symm).app
    ((schemeRealizationPullback P rank (f ≫ b) g).obj ((schemeRealizationPullback P rank b f).obj E))
  change C.inv.onSort s ≫ (C.hom.onSort s ≫
    (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s)) = _
  have h := congrArg (fun m => SchemeTensorStructure.Hom.onSort m s) C.inv_hom_id
  change C.inv.onSort s ≫ C.hom.onSort s = 𝟙 _ at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- The actual all-base unit arrow in the core. -/
private def realizationCorePullbackIdHom {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (allSchemeRealizationPullback P rank (𝟙 T)).core.obj (realizationCoreObject P rank E) ⟶
      realizationCoreObject P rank E :=
  ⟨(allSchemeRealizationPullbackId P rank T).app (realizationCoreObject P rank E).of⟩

omit [Finite sig.SortType] in
/-- Its factorization is checked before applying the frame functor. -/
private theorem realizationCorePullbackIdHom_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    realizationCorePullbackIdHom P rank E =
      realizationCoreBaseCongrHom P rank (Category.id_comp b)
        ((schemeRealizationPullback P rank b (𝟙 T)).obj E) ≫
      realizationCoreHom P rank ((schemeRealizationPullbackId P rank b).app E) := by
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    change (Scheme.Modules.pullbackId T).hom.app (E.obj.carrier s) =
      (realizationCoreBaseCongrHom P rank (Category.id_comp b)
        ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).iso.hom.hom.2.onSort s ≫
        ((schemeRealizationPullbackId P rank b).app E).hom.hom.onSort s
    rw [realizationCoreBaseCongrHom_onSort]
    exact (realizationCorePullbackId_onSort P rank b E s).symm

/-- The actual positive all-base composition arrow in the core. -/
private def realizationCorePullbackCompHom {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) :
    (allSchemeRealizationPullback P rank g).core.obj
        ((allSchemeRealizationPullback P rank f).core.obj (realizationCoreObject P rank E)) ⟶
      (allSchemeRealizationPullback P rank (g ≫ f)).core.obj (realizationCoreObject P rank E) :=
  ⟨(allSchemeRealizationPullbackComp P rank f g).app (realizationCoreObject P rank E).of⟩

omit [Finite sig.SortType] in
/-- Its original carrier map factors through the native coefficient-map transport. -/
private theorem realizationCorePullbackCompHom_eq {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) :
    realizationCorePullbackCompHom P rank E f g =
      realizationCoreBaseCongrHom P rank (Category.assoc g f b).symm
        ((schemeRealizationPullback P rank (f ≫ b) g).obj
          ((schemeRealizationPullback P rank b f).obj E)) ≫
      realizationCoreHom P rank ((schemeRealizationPullbackComp P rank b f g).app E) := by
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    change (Scheme.Modules.pullbackComp g f).hom.app (E.obj.carrier s) =
      (realizationCoreBaseCongrHom P rank (Category.assoc g f b).symm
        ((schemeRealizationPullback P rank (f ≫ b) g).obj
          ((schemeRealizationPullback P rank b f).obj E))).iso.hom.hom.2.onSort s ≫
        ((schemeRealizationPullbackComp P rank b f g).app E).hom.hom.onSort s
    rw [realizationCoreBaseCongrHom_onSort]
    exact (realizationCorePullbackComp_onSort P rank b E f g s).symm

/-- Read a transported fixed-base isomorphism through native frame maps only. -/
private theorem realizationCoreBaseIso_frame_heq {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c) (E : SchemeRealization P rank b)
    {F : SchemeRealization P rank c}
    (e : (schemeRealizationBaseMapCongr P rank h).functor.obj E ≅ F) :
    HEq ((realizationFrameFunctor P rank T).map
      (realizationCoreBaseCongrHom P rank h E ≫ realizationCoreHom P rank e)).iso.iso.hom.left
      ((frameSchemeBaseMapCongrIso P rank h E).hom.left ≫
        (frameSchemeIsoOfRealizationIso P rank e).hom.left) := by
  have hl := realizationCoreBaseCongrHom_frame_heq P rank h E
  have hr := realizationFrameFunctor_map_core_hom_heq P rank e
  with_unfolding_all
    let l : (frameScheme P rank E).left ⟶
        (frameScheme P rank ((schemeRealizationBaseMapCongr P rank h).functor.obj E)).left :=
      ((realizationFrameFunctor P rank T).map (realizationCoreBaseCongrHom P rank h E)).iso.iso.hom.left
    let r : (frameScheme P rank ((schemeRealizationBaseMapCongr P rank h).functor.obj E)).left ⟶
        (frameScheme P rank F).left :=
      ((realizationFrameFunctor P rank T).map (realizationCoreHom P rank e)).iso.iso.hom.left
    have hle : l = (frameSchemeBaseMapCongrIso P rank h E).hom.left := eq_of_heq hl
    have hre : r = (frameSchemeIsoOfRealizationIso P rank e).hom.left := eq_of_heq hr
    have hcomp : HEq ((realizationFrameFunctor P rank T).map
        (realizationCoreBaseCongrHom P rank h E ≫ realizationCoreHom P rank e)).iso.iso.hom.left
        (l ≫ r) := by
      rw [CategoryTheory.Functor.map_comp]
      rfl
    exact hcomp.trans (heq_of_eq (by rw [hle, hre]))

/-- The raw unit map is the native frame unit comparison. -/
private theorem realizationCorePullbackIdHom_frame_heq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    HEq ((realizationFrameFunctor P rank T).map (realizationCorePullbackIdHom P rank E)).iso.iso.hom.left
      ((frameSchemeBaseMapCongrIso P rank (Category.id_comp b)
        ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).hom.left ≫
        (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullbackId P rank b).app E)).hom.left) := by
  rw [realizationCorePullbackIdHom_eq]
  dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj]
  exact realizationCoreBaseIso_frame_heq P rank (Category.id_comp b)
    ((schemeRealizationPullback P rank b (𝟙 T)).obj E) ((schemeRealizationPullbackId P rank b).app E)

/-- The positive raw composition map is the native frame composition comparison. -/
private theorem realizationCorePullbackCompHom_frame_heq {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) :
    HEq ((realizationFrameFunctor P rank V).map
      (realizationCorePullbackCompHom P rank E f g)).iso.iso.hom.left
      ((frameSchemeBaseMapCongrIso P rank (Category.assoc g f b).symm
        ((schemeRealizationPullback P rank (f ≫ b) g).obj
          ((schemeRealizationPullback P rank b f).obj E))).hom.left ≫
        (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullbackComp P rank b f g).app E)).hom.left) := by
  rw [realizationCorePullbackCompHom_eq]
  dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj]
  exact realizationCoreBaseIso_frame_heq P rank (Category.assoc g f b).symm
    ((schemeRealizationPullback P rank (f ≫ b) g).obj
      ((schemeRealizationPullback P rank b f).obj E)) ((schemeRealizationPullbackComp P rank b f g).app E)

/-- The actual quotient frame comparison has the native unit constraint. -/
private theorem quotientFramePullbackId {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (quotientFramePullbackIso P rank E (𝟙 T)).hom ≫
        quotientPullbackIdComponent (quotientObjectOfRealization P rank E) =
      (realizationFrameFunctor P rank T).map (realizationCorePullbackIdHom P rank E) := by
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  have hc := quotientFramePullbackIso_hom_heq P rank E (𝟙 T)
  have hm := realizationCorePullbackIdHom_frame_heq P rank E
  with_unfolding_all
    let c : (frameScheme P rank ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).left ⟶
        pullback (frameScheme P rank E).hom (𝟙 T) :=
      (quotientFramePullbackIso P rank E (𝟙 T)).hom.iso.iso.hom.left
    let d : pullback (frameScheme P rank E).hom (𝟙 T) ⟶ (frameScheme P rank E).left :=
      (quotientPullbackIdComponent (quotientObjectOfRealization P rank E)).iso.iso.hom.left
    let m : (frameScheme P rank ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).left ⟶
        (frameScheme P rank E).left :=
      ((realizationFrameFunctor P rank T).map (realizationCorePullbackIdHom P rank E)).iso.iso.hom.left
    have hc' : c = (frameSchemePullbackIso P rank E (𝟙 T)).hom.left := eq_of_heq hc
    have hd : d = pullback.fst (frameScheme P rank E).hom (𝟙 T) := by rfl
    have hm' : m = (frameSchemeBaseMapCongrIso P rank (Category.id_comp b)
        ((schemeRealizationPullback P rank b (𝟙 T)).obj E)).hom.left ≫
        (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullbackId P rank b).app E)).hom.left :=
      eq_of_heq hm
    change c ≫ d = m
    rw [hc', hd, hm']
    exact (frameProjection_left P rank E (𝟙 T)).symm.trans (frameProjection_id P rank b E)

/-- The positive composition square is proved using the original total-space projection. -/
private theorem quotientFramePullbackComp_positive {T U V : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    (f : U ⟶ T) (g : V ⟶ U) :
    (realizationFrameFunctor P rank V).map (realizationCorePullbackCompHom P rank E f g) ≫
        (quotientFramePullbackIso P rank E (g ≫ f)).hom =
      ((quotientFramePullbackIso P rank ((schemeRealizationPullback P rank b f).obj E) g).hom ≫
        ((quotientFramePullbackIso P rank E f).hom).baseChange g) ≫
          quotientPullbackCompComponent (quotientObjectOfRealization P rank E) f g := by
  apply QuotientObject.Hom.baseChange_ext (g ≫ f)
  let B := (schemeRealizationPullback P rank b f).obj E
  let N := (schemeRealizationPullback P rank (f ≫ b) g).obj B
  let D := (schemeRealizationPullback P rank b (g ≫ f)).obj E
  have hk := realizationCorePullbackCompHom_frame_heq P rank E f g
  have hd := quotientFramePullbackIso_hom_heq P rank E (g ≫ f)
  have hn := quotientFramePullbackIso_hom_heq P rank B g
  have hc := quotientFramePullbackIso_hom_heq P rank E f
  with_unfolding_all
    let km : (frameScheme P rank N).left ⟶ (frameScheme P rank D).left :=
      ((realizationFrameFunctor P rank V).map (realizationCorePullbackCompHom P rank E f g)).iso.iso.hom.left
    let dm : (frameScheme P rank D).left ⟶ pullback (frameScheme P rank E).hom (g ≫ f) :=
      (quotientFramePullbackIso P rank E (g ≫ f)).hom.iso.iso.hom.left
    let nm : (frameScheme P rank N).left ⟶ pullback (frameScheme P rank B).hom g :=
      (quotientFramePullbackIso P rank B g).hom.iso.iso.hom.left
    let cm : (frameScheme P rank B).left ⟶ pullback (frameScheme P rank E).hom f :=
      (quotientFramePullbackIso P rank E f).hom.iso.iso.hom.left
    let pm : pullback (frameScheme P rank B).hom g ⟶
        pullback (pullback.snd (frameScheme P rank E).hom f) g :=
      (((quotientFramePullbackIso P rank E f).hom).baseChange g).iso.iso.hom.left
    let qm : pullback (pullback.snd (frameScheme P rank E).hom f) g ⟶
        pullback (frameScheme P rank E).hom (g ≫ f) :=
      (quotientPullbackCompComponent (quotientObjectOfRealization P rank E) f g).iso.iso.hom.left
    let proj := pullback.fst (frameScheme P rank E).hom (g ≫ f)
    let outerFst := pullback.fst (pullback.snd (frameScheme P rank E).hom f) g
    let innerFst := pullback.fst (frameScheme P rank B).hom g
    let baseFst := pullback.fst (frameScheme P rank E).hom f
    have hkm : km = (frameSchemeBaseMapCongrIso P rank (Category.assoc g f b).symm N).hom.left ≫
        (frameSchemeIsoOfRealizationIso P rank ((schemeRealizationPullbackComp P rank b f g).app E)).hom.left :=
      eq_of_heq hk
    have hdm : dm = (frameSchemePullbackIso P rank E (g ≫ f)).hom.left := eq_of_heq hd
    have hnm : nm = (frameSchemePullbackIso P rank B g).hom.left := eq_of_heq hn
    have hcm : cm = (frameSchemePullbackIso P rank E f).hom.left := eq_of_heq hc
    have hq : qm ≫ proj = outerFst ≫ baseFst :=
      quotientPullbackCompComponent_fst (quotientObjectOfRealization P rank E) f g
    have hp : pm ≫ outerFst = innerFst ≫ cm :=
      (quotientFramePullbackIso P rank E f).hom.baseChange_fst g
    have hdproj : dm ≫ proj = (frameProjection P rank E (g ≫ f)).left := by
      rw [hdm]
      exact (frameProjection_left P rank E (g ≫ f)).symm
    have hnproj : nm ≫ innerFst = (frameProjection P rank B g).left := by
      rw [hnm]
      exact (frameProjection_left P rank B g).symm
    have hcproj : cm ≫ baseFst = (frameProjection P rank E f).left := by
      rw [hcm]
      exact (frameProjection_left P rank E f).symm
    have hleft : (km ≫ dm) ≫ proj =
        (frameProjection P rank B g).left ≫ (frameProjection P rank E f).left := by
      rw [Category.assoc, hdproj, hkm]
      simpa only [Category.assoc] using (frameProjection_comp P rank b E f g).symm
    have hright : ((nm ≫ pm) ≫ qm) ≫ proj =
        (frameProjection P rank B g).left ≫ (frameProjection P rank E f).left := by
      calc
        ((nm ≫ pm) ≫ qm) ≫ proj = nm ≫ pm ≫ (qm ≫ proj) := by simp only [Category.assoc]
        _ = nm ≫ pm ≫ (outerFst ≫ baseFst) := by rw [hq]
        _ = nm ≫ (pm ≫ outerFst) ≫ baseFst := by simp only [Category.assoc]
        _ = nm ≫ (innerFst ≫ cm) ≫ baseFst := by rw [hp]
        _ = (nm ≫ innerFst) ≫ (cm ≫ baseFst) := by simp only [Category.assoc]
        _ = _ := by rw [hnproj, hcproj]
    change (km ≫ dm) ≫ proj = ((nm ≫ pm) ≫ qm) ≫ proj
    exact hleft.trans hright.symm

/-- Invert a commuting square before specializing its arrows to frame schemes. -/
private theorem inverseSquareOfPositive {C : Type*} [Category C] {A B X Y : C}
    (c : A ≅ B) (d : X ≅ Y) (u : B ⟶ Y) (v : A ⟶ X)
    (h : c.hom ≫ u = v ≫ d.hom) : u ≫ d.inv = c.inv ≫ v := by
  apply (cancel_epi c.hom).mp
  have h' := congrArg (fun z => z ≫ d.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp] using h'

omit [Finite sig.SortType] in
/-- Read the core pseudofunctor's actual unit before applying any frame functor. -/
private theorem realizationCorePF_mapId {a : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    {b : a.as.unop ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    ((schemeRealizationCorePseudofunctor P rank).mapId a).hom.toNatTrans.app
        (realizationCoreObject P rank E) = realizationCorePullbackIdHom P rank E := by
  apply Core.hom_ext
  change ((allSchemeRealizationPullbackId P rank a.as.unop).app
      (realizationCoreObject P rank E).of).hom ≫ 𝟙 _ =
    ((allSchemeRealizationPullbackId P rank a.as.unop).app (realizationCoreObject P rank E).of).hom
  exact Category.comp_id _

omit [Finite sig.SortType] in
/-- The inverse core composition constraint is the original positive comparison. -/
private theorem realizationCorePF_mapComp_inv {a d c : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : a ⟶ d) (g : d ⟶ c)
    {b : a.as.unop ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    ((schemeRealizationCorePseudofunctor P rank).mapComp f g).inv.toNatTrans.app
        (realizationCoreObject P rank E) =
      realizationCorePullbackCompHom P rank E f.as.unop g.as.unop := by
  apply Core.hom_ext
  change 𝟙 _ ≫ ((allSchemeRealizationPullbackComp P rank f.as.unop g.as.unop).app
      (realizationCoreObject P rank E).of).hom =
    ((allSchemeRealizationPullbackComp P rank f.as.unop g.as.unop).app
      (realizationCoreObject P rank E).of).hom
  exact Category.id_comp _

omit [Finite sig.SortType] in
/-- Its forward constraint is the inverse of that same actual core arrow. -/
private theorem realizationCorePF_mapComp_hom {a d c : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : a ⟶ d) (g : d ⟶ c)
    {b : a.as.unop ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    ((schemeRealizationCorePseudofunctor P rank).mapComp f g).hom.toNatTrans.app
        (realizationCoreObject P rank E) =
      (asIso (realizationCorePullbackCompHom P rank E f.as.unop g.as.unop)).inv := by
  let i := (Cat.Hom.toNatIso ((schemeRealizationCorePseudofunctor P rank).mapComp f g)).app
    (realizationCoreObject P rank E)
  have hp : i.inv = realizationCorePullbackCompHom P rank E f.as.unop g.as.unop :=
    realizationCorePF_mapComp_inv P rank f g E
  change i.hom = _
  apply (cancel_mono i.inv).mp
  rw [i.hom_inv_id, hp]
  exact (asIso (realizationCorePullbackCompHom P rank E f.as.unop g.as.unop)).inv_hom_id.symm

/-- Read only the component field of the established frame naturality isomorphism. -/
private theorem realizationFrameNaturality_hom_app {T U : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (Cat.Hom.isoMk (realizationFrameNaturality P rank f)).hom.toNatTrans.app
        (realizationCoreObject P rank E) = (quotientFramePullbackIso P rank E f).hom := rfl

/-- A quotient identity component is read before specializing its object to a frame torsor. -/
private theorem quotientPF_mapId_app {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ)
    (Q : QuotientObject action a.as.unop) :
    ((quotientPseudofunctor action).mapId a).hom.toNatTrans.app Q =
      quotientPullbackIdComponent Q := rfl

/-- The quotient composition component retains the inverse of the original native comparison. -/
private theorem quotientPF_mapComp_hom_app {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {a d c : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : a ⟶ d) (g : d ⟶ c) (Q : QuotientObject action a.as.unop) :
    ((quotientPseudofunctor action).mapComp f g).hom.toNatTrans.app Q =
      (asIso (quotientPullbackCompComponent Q f.as.unop g.as.unop)).inv := rfl

omit [Finite sig.SortType] in
/-- Reading a core pullback object does not expand its coherence proofs. -/
private theorem realizationCorePF_map_obj {a d : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : a ⟶ d) {b : a.as.unop ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    ((schemeRealizationCorePseudofunctor P rank).map f).toFunctor.obj (realizationCoreObject P rank E) =
      realizationCoreObject P rank ((schemeRealizationPullback P rank b f.as.unop).obj E) := rfl

/-- Read the ordinary native pullback map before specializing a quotient arrow. -/
private theorem quotientPF_map_map {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) {a d : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : a ⟶ d) {Q R : QuotientObject action a.as.unop} (h : Q ⟶ R) :
    ((quotientPseudofunctor action).map f).toFunctor.map h = h.baseChange f.as.unop := rfl

/-- Native quotient identity algebra is kept separate from composition in Cat. -/
private theorem quotientHom_id_comp {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {A B : QuotientObject action T} (h : A ⟶ B) :
    𝟙 A ≫ h = h := Category.id_comp h

/-- Native quotient right identities do not rewrite functors between fibers. -/
private theorem quotientHom_comp_id {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {A B : QuotientObject action T} (h : A ⟶ B) :
    h ≫ 𝟙 B = h := Category.comp_id h

/-- Read the whole comparison after a core pullback, without rewriting its dependent object. -/
private theorem realizationFrameNaturality_pullback_hom_app
    {a d c : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : a ⟶ d) (g : d ⟶ c)
    {b : a.as.unop ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) :
    (Cat.Hom.isoMk (realizationFrameNaturality P rank g.as.unop)).hom.toNatTrans.app
        (((schemeRealizationCorePseudofunctor P rank).map f).toFunctor.obj
          (realizationCoreObject P rank E)) =
      (quotientFramePullbackIso P rank ((schemeRealizationPullback P rank b f.as.unop).obj E)
        g.as.unop).hom := rfl

/-- The component functor is a reducible name for the original actual frame functor. -/
private abbrev realizationFrameApp (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (schemeRealizationCorePseudofunctor P rank).obj a ⟶
      (quotientPseudofunctor (basedAction P rank)).obj a :=
  (realizationFrameFunctor P rank a.as.unop).toCatHom

/-- The original actual pullback isomorphism, named before its coherence proofs. -/
private abbrev realizationFrameNatCat {a d : LocallyDiscrete (Scheme.{u})ᵒᵖ} (f : a ⟶ d) :
    (schemeRealizationCorePseudofunctor P rank).map f ≫ realizationFrameApp P rank d ≅
      realizationFrameApp P rank a ≫ (quotientPseudofunctor (basedAction P rank)).map f :=
  Cat.Hom.isoMk (realizationFrameNaturality P rank f.as.unop)

/-- The native frame unit proves the entire Cat-valued unit coherence. -/
private theorem realizationFrameNatCat_id (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    (realizationFrameNatCat P rank (𝟙 a)).hom ≫
        Bicategory.whiskerLeft (realizationFrameApp P rank a)
          ((quotientPseudofunctor (basedAction P rank)).mapId a).hom =
      Bicategory.whiskerRight ((schemeRealizationCorePseudofunctor P rank).mapId a).hom
          (realizationFrameApp P rank a) ≫
        (Bicategory.leftUnitor (realizationFrameApp P rank a)).hom ≫
        (Bicategory.rightUnitor (realizationFrameApp P rank a)).inv := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext E
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans,
    CategoryTheory.Functor.leftUnitor_hom_app, CategoryTheory.Functor.rightUnitor_inv_app]
  rcases E with ⟨⟨⟨⟨b⟩, A⟩, hA⟩⟩
  let E0 : SchemeRealization P rank b := ⟨A, hA⟩
  erw [realizationFrameNaturality_hom_app P rank E0 (𝟙 a.as.unop),
    quotientPF_mapId_app, realizationCorePF_mapId P rank E0]
  conv_rhs =>
    arg 2
    erw [quotientHom_id_comp]
  conv_rhs => erw [quotientHom_comp_id]
  exact quotientFramePullbackId P rank E0

/-- The positive native square proves the entire Cat-valued composition coherence. -/
private theorem realizationFrameNatCat_comp {a d c : LocallyDiscrete (Scheme.{u})ᵒᵖ}
    (f : a ⟶ d) (g : d ⟶ c) :
    (realizationFrameNatCat P rank (f ≫ g)).hom ≫
        Bicategory.whiskerLeft (realizationFrameApp P rank a)
          ((quotientPseudofunctor (basedAction P rank)).mapComp f g).hom =
      Bicategory.whiskerRight ((schemeRealizationCorePseudofunctor P rank).mapComp f g).hom
          (realizationFrameApp P rank c) ≫
        (Bicategory.associator ((schemeRealizationCorePseudofunctor P rank).map f)
          ((schemeRealizationCorePseudofunctor P rank).map g) (realizationFrameApp P rank c)).hom ≫
        Bicategory.whiskerLeft ((schemeRealizationCorePseudofunctor P rank).map f)
          (realizationFrameNatCat P rank g).hom ≫
        (Bicategory.associator ((schemeRealizationCorePseudofunctor P rank).map f)
          (realizationFrameApp P rank d) ((quotientPseudofunctor (basedAction P rank)).map g)).inv ≫
        Bicategory.whiskerRight (realizationFrameNatCat P rank f).hom
          ((quotientPseudofunctor (basedAction P rank)).map g) ≫
        (Bicategory.associator (realizationFrameApp P rank a)
          ((quotientPseudofunctor (basedAction P rank)).map f)
          ((quotientPseudofunctor (basedAction P rank)).map g)).hom := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext E
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
    CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app]
  rcases E with ⟨⟨⟨⟨b⟩, A⟩, hA⟩⟩
  let E0 : SchemeRealization P rank b := ⟨A, hA⟩
  conv_lhs =>
    arg 1
    erw [realizationFrameNaturality_hom_app P rank E0 (g.as.unop ≫ f.as.unop)]
  conv_lhs =>
    arg 2
    erw [quotientPF_mapComp_hom_app]
  conv_rhs =>
    arg 1
    erw [realizationCorePF_mapComp_hom P rank f g E0]
  conv_rhs =>
    arg 2
    arg 2
    arg 1
    erw [realizationFrameNaturality_pullback_hom_app P rank f g E0]
  conv_rhs =>
    arg 2
    arg 2
    arg 2
    arg 2
    arg 1
    erw [realizationFrameNaturality_hom_app P rank E0 f.as.unop]
  conv_rhs =>
    arg 2
    arg 2
    arg 2
    arg 2
    arg 1
    erw [quotientPF_map_map]
  let i := (realizationFrameFunctor P rank c.as.unop).mapIso
    (asIso (realizationCorePullbackCompHom P rank E0 f.as.unop g.as.unop))
  let j := asIso (quotientPullbackCompComponent (quotientObjectOfRealization P rank E0)
    f.as.unop g.as.unop)
  let u := (quotientFramePullbackIso P rank E0 (g.as.unop ≫ f.as.unop)).hom
  let v := (quotientFramePullbackIso P rank
      ((schemeRealizationPullback P rank b f.as.unop).obj E0) g.as.unop).hom ≫
    ((quotientFramePullbackIso P rank E0 f.as.unop).hom).baseChange g.as.unop
  conv_rhs =>
    arg 2
    erw [quotientHom_id_comp]
    arg 2
    erw [quotientHom_id_comp, quotientHom_comp_id]
  change u ≫ j.inv = i.inv ≫ v
  exact inverseSquareOfPositive i j u v
    (quotientFramePullbackComp_positive P rank E0 f.as.unop g.as.unop)

/-- The forward functor in Theorem 6.7 forms the frame torsor and its
right-equivariant primitive-coefficient map on objects and isomorphisms. -/
def realizationToQuotient : (schemeRealizationCorePseudofunctor P rank).StrongTrans
    (quotientPseudofunctor (basedAction P rank)) where
  app a := realizationFrameApp P rank a
  naturality f := realizationFrameNatCat P rank f
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    rw [show η = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id a := realizationFrameNatCat_id P rank a
  naturality_comp f g := realizationFrameNatCat_comp P rank f g

/-- Each component is the original functor on actual realization frames. -/
theorem realizationToQuotient_app (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    ((realizationToQuotient P rank).app a).toFunctor =
      realizationFrameFunctor P rank a.as.unop := rfl

/-- The forward strong transformation's object map is the actual frame
torsor construction, under the quotient's semantic fiber equivalence. -/
def realizationToQuotient_obj {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) :
    (quotientFiber (basedAction P rank) T).functor.obj
      (((realizationToQuotient P rank).app (.mk (op T))).toFunctor.obj
        (realizationFiberObject P rank E)) ≅ quotientObjectOfRealization P rank E :=
  eqToIso (realizationFrameFunctor_obj_core P rank E)

end

end SHIGURE.RealizationFamilies.Quotient
