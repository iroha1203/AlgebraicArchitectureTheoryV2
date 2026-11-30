import Formal.SHIGURE.Part2.Quotient.RealizationIsoScheme
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Isomorphisms retaining the coefficient-base equality

The raw structure-isomorphism scheme is restricted to the equalizer of
the two coefficient maps. Its points retain exactly the discrete-base
condition in the all-base realization category.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
universe u

/-- Restrict a parameter space to the equality locus of two actual base maps. -/
def coefficientEqualizerSpace {T S : Scheme.{u}} (I : Over T) (b c : T ⟶ S) : Over T :=
  Over.mk (pullback.fst I.hom (equalizer.ι b c) ≫ I.hom)

/-- A point in the restricted space consists of the original point and the base equality. -/
def coefficientEqualizerSpacePoints {T S U : Scheme.{u}} (I : Over T)
    (b c : T ⟶ S) (g : U ⟶ T) :
    (Over.mk g ⟶ coefficientEqualizerSpace I b c) ≃
      {_a : Over.mk g ⟶ I // g ≫ b = g ≫ c} where
  toFun x := ⟨Over.homMk (x.left ≫ pullback.fst I.hom (equalizer.ι b c)) (by
    simpa only [Category.assoc] using Over.w x), by
    have hx : x.left ≫ pullback.snd I.hom (equalizer.ι b c) ≫ equalizer.ι b c = g := by
      rw [← pullback.condition]
      simpa only [Category.assoc] using Over.w x
    rw [← hx]
    exact congrArg (fun z => x.left ≫ pullback.snd I.hom (equalizer.ι b c) ≫ z)
      (equalizer.condition b c)⟩
  invFun x := Over.homMk
    (pullback.lift x.1.left (equalizer.lift g x.2) (by simp only [equalizer.lift_ι]; exact Over.w x.1))
    (by
      change pullback.lift _ _ _ ≫ (pullback.fst I.hom (equalizer.ι b c) ≫ I.hom) = g
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w x.1)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst I.hom (equalizer.ι b c) = _
      exact pullback.lift_fst _ _ _
    · change pullback.lift _ _ _ ≫ pullback.snd I.hom (equalizer.ι b c) = _
      apply (cancel_mono (equalizer.ι b c)).mp
      simp only [Category.assoc, pullback.lift_snd_assoc, equalizer.lift_ι]
      rw [← pullback.condition, ← Category.assoc]
      exact (Over.w x).symm
  right_inv x := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

/-- The equalizer restriction remains affine over the original base for separated targets. -/
theorem coefficientEqualizerSpace_affine {T S : Scheme.{u}} (I : Over T)
    (b c : T ⟶ S) [IsAffineHom I.hom] [S.IsSeparated] :
    IsAffineHom (coefficientEqualizerSpace I b c).hom := by
  change IsAffineHom (pullback.fst I.hom (equalizer.ι b c) ≫ I.hom)
  haveI : IsAffineHom (equalizer.ι b c) := inferInstance
  haveI : IsAffineHom (pullback.fst I.hom (equalizer.ι b c)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  infer_instance

/-- The original parameter is retained by projection from the equality restriction. -/
def coefficientEqualizerSpaceForget {T S : Scheme.{u}} (I : Over T) (b c : T ⟶ S) :
    coefficientEqualizerSpace I b c ⟶ I :=
  Over.homMk (pullback.fst I.hom (equalizer.ι b c)) rfl

/-- Reading the original point is actual postcomposition with the projection. -/
theorem coefficientEqualizerSpacePoints_val {T S U : Scheme.{u}} (I : Over T)
    (b c : T ⟶ S) (g : U ⟶ T) (a : Over.mk g ⟶ coefficientEqualizerSpace I b c) :
    (coefficientEqualizerSpacePoints I b c g a).1 = a ≫ coefficientEqualizerSpaceForget I b c := rfl

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The raw structure-isomorphism space before imposing the coefficient-map equality. -/
def allBaseRawIsoScheme {T : Scheme.{u}} (E F : allSchemeRealizations P rank T) : Over T :=
  structureIsoScheme E.obj.2 F.obj.2
    (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1)

/-- An actual scheme parametrizing all-base realization isomorphisms. -/
def allBaseRealizationIsoScheme {T : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) : Over T :=
  coefficientEqualizerSpace (allBaseRawIsoScheme P rank E F) E.obj.1.as F.obj.1.as

/-- The all-base isomorphism scheme is affine over its original test scheme. -/
theorem allBaseRealizationIsoScheme_affine {T : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) :
    IsAffineHom (allBaseRealizationIsoScheme P rank E F).hom := by
  haveI : IsAffineHom (allBaseRawIsoScheme P rank E F).hom :=
    structureIsoScheme_affine E.obj.2 F.obj.2
      (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1)
  exact coefficientEqualizerSpace_affine _ _ _

/-- Forgetting the discrete coefficient factor retains exactly its equality condition. -/
def allBaseStructureIsoEquiv {T : Scheme.{u}} (E F : allSchemeRealizations P rank T) :
    (E ≅ F) ≃ {_i : E.obj.2 ≅ F.obj.2 // E.obj.1.as = F.obj.1.as} where
  toFun e := ⟨{
    hom := e.hom.hom.2
    inv := e.inv.hom.2
    hom_inv_id := congrArg (fun f => f.hom.2) e.hom_inv_id
    inv_hom_id := congrArg (fun f => f.hom.2) e.inv_hom_id },
    Discrete.eq_of_hom e.hom.hom.1⟩
  invFun h := ObjectProperty.isoMk _
    (Iso.prod (eqToIso (Discrete.ext h.2)) h.1)
  left_inv e := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv h := by
    apply Subtype.ext
    apply Iso.ext
    rfl

/-- Every test point is an actual structure-preserving isomorphism with its original coefficient equality. -/
def allBaseRealizationIsoSchemePoints {T U : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) (g : U ⟶ T) :
    (Over.mk g ⟶ allBaseRealizationIsoScheme P rank E F) ≃
      ((allSchemeRealizationPullback P rank g).obj E ≅
        (allSchemeRealizationPullback P rank g).obj F) := by
  let raw := structureIsoSchemePoints E.obj.2 F.obj.2
    (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1) g
  let baseEq := g ≫ E.obj.1.as = g ≫ F.obj.1.as
  let pair := raw.subtypeEquiv (p := fun _ => baseEq) (q := fun _ => baseEq)
    (fun _ => Iff.rfl)
  exact (coefficientEqualizerSpacePoints (allBaseRawIsoScheme P rank E F)
    E.obj.1.as F.obj.1.as g).trans
      (pair.trans (allBaseStructureIsoEquiv P rank
        ((allSchemeRealizationPullback P rank g).obj E)
        ((allSchemeRealizationPullback P rank g).obj F)).symm)

/-- The all-base classifier retains exactly the raw structure classifier. -/
theorem allBaseRealizationIsoSchemePoints_raw {T U : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) (g : U ⟶ T)
    (a : Over.mk g ⟶ allBaseRealizationIsoScheme P rank E F) :
    (allBaseStructureIsoEquiv P rank
      ((allSchemeRealizationPullback P rank g).obj E)
      ((allSchemeRealizationPullback P rank g).obj F)
      (allBaseRealizationIsoSchemePoints P rank E F g a)).1 =
    structureIsoSchemePoints E.obj.2 F.obj.2
      (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1) g
      (a ≫ coefficientEqualizerSpaceForget (allBaseRawIsoScheme P rank E F)
        E.obj.1.as F.obj.1.as) := by
  let raw := structureIsoSchemePoints E.obj.2 F.obj.2
    (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1) g
  let pair := raw.subtypeEquiv
    (p := fun _ => g ≫ E.obj.1.as = g ≫ F.obj.1.as)
    (q := fun _ => g ≫ E.obj.1.as = g ≫ F.obj.1.as) (fun _ => Iff.rfl)
  let x := pair (coefficientEqualizerSpacePoints (allBaseRawIsoScheme P rank E F)
    E.obj.1.as F.obj.1.as g a)
  exact congrArg Subtype.val ((allBaseStructureIsoEquiv P rank
    ((allSchemeRealizationPullback P rank g).obj E)
    ((allSchemeRealizationPullback P rank g).obj F)).right_inv x)

/-- Pull back the actual structure isomorphism and its coefficient equality along any slice map. -/
def pullAllBaseRealizationIsoOver {T U V : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g)
    (i : (allSchemeRealizationPullback P rank g).obj E ≅
      (allSchemeRealizationPullback P rank g).obj F) :
    (allSchemeRealizationPullback P rank g').obj E ≅
      (allSchemeRealizationPullback P rank g').obj F := by
  let v := allBaseStructureIsoEquiv P rank
    ((allSchemeRealizationPullback P rank g).obj E)
    ((allSchemeRealizationPullback P rank g).obj F) i
  refine (allBaseStructureIsoEquiv P rank
    ((allSchemeRealizationPullback P rank g').obj E)
    ((allSchemeRealizationPullback P rank g').obj F)).symm ?_
  refine ⟨pullStructureTestIso E.obj.2 F.obj.2
    (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1) t v.1, ?_⟩
  have h : g ≫ E.obj.1.as = g ≫ F.obj.1.as := v.2
  change g' ≫ E.obj.1.as = g' ≫ F.obj.1.as
  have hg : t.left ≫ g = g' := Over.w t
  have h' : (t.left ≫ g) ≫ E.obj.1.as = (t.left ≫ g) ≫ F.obj.1.as := by
    simpa only [Category.assoc] using congrArg (fun z => t.left ≫ z) h
  exact ((congrArg (fun z => z ≫ E.obj.1.as) hg).symm.trans h').trans
    (congrArg (fun z => z ≫ F.obj.1.as) hg)

/-- Forgetting the all-base pullback is the original actual sheaf pullback. -/
theorem pullAllBaseRealizationIsoOver_raw {T U V : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g)
    (i : (allSchemeRealizationPullback P rank g).obj E ≅
      (allSchemeRealizationPullback P rank g).obj F) :
    (allBaseStructureIsoEquiv P rank
      ((allSchemeRealizationPullback P rank g').obj E)
      ((allSchemeRealizationPullback P rank g').obj F)
      (pullAllBaseRealizationIsoOver P rank E F t i)).1 =
    pullStructureTestIso E.obj.2 F.obj.2
      (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1) t
      (allBaseStructureIsoEquiv P rank
        ((allSchemeRealizationPullback P rank g).obj E)
        ((allSchemeRealizationPullback P rank g).obj F) i).1 := by
  unfold pullAllBaseRealizationIsoOver
  rw [Equiv.apply_symm_apply]

/-- The all-test classifier is natural for every actual slice morphism. -/
theorem allBaseRealizationIsoSchemePoints_natural_over {T U V : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ allBaseRealizationIsoScheme P rank E F) :
    allBaseRealizationIsoSchemePoints P rank E F g' (t ≫ a) =
      pullAllBaseRealizationIsoOver P rank E F t
        (allBaseRealizationIsoSchemePoints P rank E F g a) := by
  apply (allBaseStructureIsoEquiv P rank
    ((allSchemeRealizationPullback P rank g').obj E)
    ((allSchemeRealizationPullback P rank g').obj F)).injective
  apply Subtype.ext
  rw [allBaseRealizationIsoSchemePoints_raw, pullAllBaseRealizationIsoOver_raw,
    allBaseRealizationIsoSchemePoints_raw]
  simpa only [Category.assoc] using
    structureIsoSchemePoints_natural E.obj.2 F.obj.2
      (fun s => (E.property.1 s).1) (fun s => (F.property.1 s).1) t
      (a ≫ coefficientEqualizerSpaceForget (allBaseRawIsoScheme P rank E F)
        E.obj.1.as F.obj.1.as)

/-- The actual universal all-base realization isomorphism. -/
def allBaseRealizationIsoSchemeUniversal {T : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) :
    (allSchemeRealizationPullback P rank (allBaseRealizationIsoScheme P rank E F).hom).obj E ≅
      (allSchemeRealizationPullback P rank (allBaseRealizationIsoScheme P rank E F).hom).obj F :=
  allBaseRealizationIsoSchemePoints P rank E F (allBaseRealizationIsoScheme P rank E F).hom
    (Over.homMk (𝟙 _) (Category.id_comp _))

/-- Every classified isomorphism is the actual pullback of the universal one. -/
theorem allBaseRealizationIsoSchemePoints_universal {T U : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) (g : U ⟶ T)
    (a : Over.mk g ⟶ allBaseRealizationIsoScheme P rank E F) :
    allBaseRealizationIsoSchemePoints P rank E F g a =
      pullAllBaseRealizationIsoOver P rank E F (Over.homMk a.left a.w)
        (allBaseRealizationIsoSchemeUniversal P rank E F) := by
  have h := allBaseRealizationIsoSchemePoints_natural_over P rank E F
    (Over.homMk a.left a.w : Over.mk g ⟶ Over.mk (allBaseRealizationIsoScheme P rank E F).hom)
    (Over.homMk (𝟙 _) (Category.id_comp _))
  have ha : (Over.homMk a.left a.w : Over.mk g ⟶ Over.mk (allBaseRealizationIsoScheme P rank E F).hom) ≫
      (Over.homMk (𝟙 _) (Category.id_comp _) : Over.mk (allBaseRealizationIsoScheme P rank E F).hom ⟶
        allBaseRealizationIsoScheme P rank E F) = a := by
    apply Over.OverMorphism.ext
    exact Category.comp_id _
  rw [ha] at h
  exact h

/-- The canonical slice comparison uses the existing realization pullback composition. -/
@[irreducible] def allBaseRealizationPullbackOverIso {T U V : Scheme.{u}}
    (E : allSchemeRealizations P rank T) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g) :
    (allSchemeRealizationPullback P rank t.left).obj
      ((allSchemeRealizationPullback P rank g).obj E) ≅
        (allSchemeRealizationPullback P rank g').obj E :=
  (allSchemeRealizationPullbackComp P rank g t.left).app E ≪≫
    eqToIso (congrArg (fun f => (allSchemeRealizationPullback P rank f).obj E) (Over.w t))

/-- The all-base structure-isomorphism comparison preserves composition. -/
private theorem allBaseStructureIsoEquiv_trans {T : Scheme.{u}}
    {E F H : allSchemeRealizations P rank T} (e : E ≅ F) (f : F ≅ H) :
    (allBaseStructureIsoEquiv P rank E H (e ≪≫ f)).1 =
      (allBaseStructureIsoEquiv P rank E F e).1 ≪≫
        (allBaseStructureIsoEquiv P rank F H f).1 := by
  apply Iso.ext
  rfl

/-- Read a composite using the two identified underlying structure isomorphisms. -/
private theorem allBaseStructureIsoEquiv_trans_of_eq {T : Scheme.{u}}
    {E F H : allSchemeRealizations P rank T} (e : E ≅ F) (f : F ≅ H)
    (l : E.obj.2 ≅ F.obj.2) (r : F.obj.2 ≅ H.obj.2)
    (he : (allBaseStructureIsoEquiv P rank E F e).1 = l)
    (hf : (allBaseStructureIsoEquiv P rank F H f).1 = r) :
    (allBaseStructureIsoEquiv P rank E H (e ≪≫ f)).1 = l ≪≫ r :=
  (allBaseStructureIsoEquiv_trans P rank e f).trans (congrArg₂ (· ≪≫ ·) he hf)

/-- The all-base comparison preserves isomorphisms induced by equality. -/
private theorem allBaseStructureIsoEquiv_eqToIso {T : Scheme.{u}}
    {E F : allSchemeRealizations P rank T} (h : E = F) :
    (allBaseStructureIsoEquiv P rank E F (eqToIso h)).1 =
      eqToIso (congrArg (fun A => A.obj.2) h) := by
  subst F
  rfl

/-- Read the underlying structure isomorphism of the actual pullback-composition comparison. -/
private theorem allBaseRealizationPullbackComp_raw {T U V : Scheme.{u}}
    (E : allSchemeRealizations P rank T) (g : U ⟶ T) (f : V ⟶ U) :
    (allBaseStructureIsoEquiv P rank
      ((allSchemeRealizationPullback P rank f).obj
        ((allSchemeRealizationPullback P rank g).obj E))
      ((allSchemeRealizationPullback P rank (f ≫ g)).obj E)
      ((allSchemeRealizationPullbackComp P rank g f).app E)).1 =
    pullStructureCompIso g f E.obj.2 (fun s => (E.property.1 s).1) := by
  apply Iso.ext
  rfl

/-- Read the underlying structure isomorphism of pullback along equal scheme maps. -/
private theorem allBaseRealizationPullbackCongr_raw {T U : Scheme.{u}}
    (E : allSchemeRealizations P rank T) {g g' : U ⟶ T} (h : g = g') :
    (allBaseStructureIsoEquiv P rank
      ((allSchemeRealizationPullback P rank g).obj E)
      ((allSchemeRealizationPullback P rank g').obj E)
      (eqToIso (congrArg (fun f => (allSchemeRealizationPullback P rank f).obj E) h))).1 =
    pullStructureCongrIso h E.obj.2 (fun s => (E.property.1 s).1) := by
  subst g'
  rfl

/-- The normalized slice comparison equals the composite of the two structure comparisons. -/
private theorem structureSliceComparison {T U V : Scheme.{u}} (E : SchemeTensorStructure T sig)
    (hE : ∀ s, SchemeDescent.IsFiniteLocallyFreeModule (E.carrier s)) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g) :
    pullStructureCompIso g t.left E hE ≪≫ pullStructureCongrIso (Over.w t) E hE =
      pullStructureOverIso (Over.mk g) t E hE := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureOverIso_onSort]
  change (pullStructureCompIso g t.left E hE).hom.onSort s ≫
      (pullStructureCongrIso (Over.w t) E hE).hom.onSort s = _
  rw [pullStructureCongrIso_onSort]
  exact congrArg (· ≫ (Scheme.Modules.pullbackCongr (Over.w t)).hom.app (E.carrier s))
    (schemeStructurePullbackComp_onSort g t.left ⟨E, fun s => (hE s).quasiCoherent⟩ s)

/-- Read the underlying structure isomorphism over an isomorphism of test schemes. -/
private theorem allBaseRealizationPullbackOverIso_raw {T U V : Scheme.{u}}
    (E : allSchemeRealizations P rank T) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g) :
    (allBaseStructureIsoEquiv P rank
      ((allSchemeRealizationPullback P rank t.left).obj
        ((allSchemeRealizationPullback P rank g).obj E))
      ((allSchemeRealizationPullback P rank g').obj E)
      (allBaseRealizationPullbackOverIso P rank E t)).1 =
    pullStructureOverIso (Over.mk g) t E.obj.2 (fun s => (E.property.1 s).1) := by
  unfold allBaseRealizationPullbackOverIso
  exact (allBaseStructureIsoEquiv_trans_of_eq P rank _ _ _ _
    (allBaseRealizationPullbackComp_raw P rank E g t.left)
    (allBaseRealizationPullbackCongr_raw P rank E (Over.w t))).trans
      (structureSliceComparison E.obj.2 (fun s => (E.property.1 s).1) t)

/-- The all-base comparison preserves inverse structure isomorphisms. -/
private theorem allBaseStructureIsoEquiv_symm {T : Scheme.{u}}
    {E F : allSchemeRealizations P rank T} (e : E ≅ F) :
    (allBaseStructureIsoEquiv P rank F E e.symm).1 =
      (allBaseStructureIsoEquiv P rank E F e).1.symm := rfl

/-- The all-base comparison commutes with pullback of structure isomorphisms. -/
private theorem allBaseStructureIsoEquiv_mapIso {T U : Scheme.{u}}
    {E F : allSchemeRealizations P rank T} (f : U ⟶ T) (e : E ≅ F) :
    (allBaseStructureIsoEquiv P rank
      ((allSchemeRealizationPullback P rank f).obj E)
      ((allSchemeRealizationPullback P rank f).obj F)
      ((allSchemeRealizationPullback P rank f).mapIso e)).1 =
    pullStructureIso f (fun s => (E.property.1 s).1)
      (fun s => (F.property.1 s).1) (allBaseStructureIsoEquiv P rank E F e).1 := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureIso_onSort]
  rfl

/-- Actual pullback of test isomorphisms agrees with the fixed pseudofunctor comparisons. -/
theorem pullAllBaseRealizationIsoOver_eq {T U V : Scheme.{u}}
    (E F : allSchemeRealizations P rank T) {g : U ⟶ T} {g' : V ⟶ T}
    (t : Over.mk g' ⟶ Over.mk g)
    (i : (allSchemeRealizationPullback P rank g).obj E ≅
      (allSchemeRealizationPullback P rank g).obj F) :
    pullAllBaseRealizationIsoOver P rank E F t i =
      (allBaseRealizationPullbackOverIso P rank E t).symm ≪≫
        (allSchemeRealizationPullback P rank t.left).mapIso i ≪≫
          allBaseRealizationPullbackOverIso P rank F t := by
  apply (allBaseStructureIsoEquiv P rank _ _).injective
  apply Subtype.ext
  rw [pullAllBaseRealizationIsoOver_raw]
  simp only [allBaseStructureIsoEquiv_trans, allBaseStructureIsoEquiv_symm,
    allBaseStructureIsoEquiv_mapIso]
  rw [allBaseRealizationPullbackOverIso_raw P rank E t,
    allBaseRealizationPullbackOverIso_raw P rank F t]
  rfl

end
end SHIGURE.RealizationFamilies.Quotient
