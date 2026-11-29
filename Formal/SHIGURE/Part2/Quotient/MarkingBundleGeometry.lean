import Formal.SHIGURE.Part2.MinimalScheme.HomBundleNaturality
import Formal.SHIGURE.Part2.Quotient.FrameLocalCharts
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The scheme of freely chosen surjective markings

The carrier part of Theorem 6.7 is the open epimorphism locus in the actual
Hom vector bundle. Its points are arbitrary surjective markings, without
conditions on primitive operations. The construction uses the symmetric
relative spectrum and actual module-sheaf pullback.

## Implementation notes

The Hom bundle first represents maps between both pulled-back sheaves.
The canonical free-sheaf comparison identifies these with markings from
`𝒪^m`. Surjectivity is imposed afterwards as an open condition on stalks;
it is not part of the Hom bundle or a supplied geometric certificate.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent SHIGURE.MinimalScheme

noncomputable section
universe u
variable {X Y Z : Scheme.{u}} {S : Type u} [Finite S]

/-- The finite-rank vector bundle of all carrier markings in Theorem 6.7. -/
def markingHomBundle (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) : Over X :=
  moduleHomBundle (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE

/-- The actual tautological maps on the carrier Hom bundle. -/
def universalMarkingMap (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) (s : S) :=
  moduleHomBundleUniversalMap (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE s

/-- The open condition is stalkwise surjectivity of each actual universal map. -/
def markingOpen (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) : (markingHomBundle E hE m).left.Opens := by
  refine ⟨{x | ∀ s, Epi ((moduleStalkFunctor _ x).map (universalMarkingMap E hE m s))}, ?_⟩
  have ho (s : S) : IsOpen {x : (markingHomBundle E hE m).left |
      Epi ((moduleStalkFunctor _ x).map (universalMarkingMap E hE m s))} :=
    isOpen_moduleStalk_epi (universalMarkingMap E hE m s)
    ((freeModule_isFiniteLocallyFree X (m s)).pullback).quasiCoherent
    ((hE s).pullback)
  convert isOpen_iInter_of_finite ho using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_setOf_eq]

/-- The marking scheme is the actual open subscheme of the Hom vector bundle. -/
def markingScheme (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) : Over X :=
  Over.mk ((markingOpen E hE m).ι ≫ (markingHomBundle E hE m).hom)

/-- Its canonical inclusion is an actual open immersion into the Hom bundle. -/
def markingSchemeInclusion (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) : markingScheme E hE m ⟶ markingHomBundle E hE m :=
  Over.homMk (markingOpen E hE m).ι rfl

/-- The inclusion of surjective markings into all markings is an actual
open immersion of schemes. -/
theorem markingSchemeInclusion_isOpenImmersion (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ) :
    IsOpenImmersion (markingSchemeInclusion E hE m).left :=
  inferInstanceAs (IsOpenImmersion (markingOpen E hE m).ι)

/-- All test-scheme maps to the ambient bundle are actual free-source markings. -/
def markingHomBundlePoints (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) (g : Y ⟶ X) :
    (Over.mk g ⟶ markingHomBundle E hE m) ≃
      (∀ s, Marked.freeModuleSheaf Y (m s) ⟶ (Scheme.Modules.pullback g).obj (E s)) :=
  (moduleHomBundleHomEquiv (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE g).trans
      (Equiv.piCongrRight fun s => (freeModuleSheafPullbackIso g (m s)).homFromEquiv)

/-- The canonical composition isomorphisms inserted in slice pullback do not change whether the
 pulled-back module map is epimorphic. -/
private theorem homMapPullbackOver_epi_iff {A B : X.Modules} {g : Y ⟶ X} {g' : Z ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g)
    (a : (Scheme.Modules.pullback g).obj A ⟶ (Scheme.Modules.pullback g).obj B) :
    Epi (homMapPullbackOver t a) ↔ Epi ((Scheme.Modules.pullback t.left).map a) := by
  simp only [homMapPullbackOver, homMapPullback, epi_comp_iff_of_epi,
    epi_comp_iff_of_isIso]

/-- The universal epi locus detects precisely epimorphic actual markings,
on every test scheme and for every slice point. -/
theorem markingHomBundlePoints_epi_iff
    (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) (g : Y ⟶ X) (a : Over.mk g ⟶ markingHomBundle E hE m) :
    (∀ s, Epi (markingHomBundlePoints E hE m g a s)) ↔
      ∀ y : Y, a.left y ∈ markingOpen E hE m := by
  have hu := moduleHomBundleHomEquiv_universal
    (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE g a
  constructor
  · intro h y s
    have ha : Epi ((moduleHomBundleHomEquiv
        (fun s => Marked.freeModuleSheaf X (m s)) E
        (fun s => freeModule_isFiniteLocallyFree X (m s)) hE g a) s) := by
      have hs := h s
      change Epi ((freeModuleSheafPullbackIso g (m s)).inv ≫ _) at hs
      exact (epi_comp_iff_of_epi _ _).mp hs
    rw [hu] at ha
    have hp := (homMapPullbackOver_epi_iff a (universalMarkingMap E hE m s)).mp ha
    letI := hp
    exact (epi_pullback_stalk_iff a.left (universalMarkingMap E hE m s)
      ((freeModule_isFiniteLocallyFree X (m s)).pullback).quasiCoherent
      ((hE s).pullback) y).mp
        (epi_moduleStalk_of_epi _
          (((freeModule_isFiniteLocallyFree X (m s)).pullback).pullback).quasiCoherent
          (((hE s).pullback).pullback).quasiCoherent y)
  · intro h s
    have hp : Epi ((Scheme.Modules.pullback a.left).map (universalMarkingMap E hE m s)) :=
      epi_of_moduleStalk_epi _ (fun y =>
        (epi_pullback_stalk_iff a.left (universalMarkingMap E hE m s)
          ((freeModule_isFiniteLocallyFree X (m s)).pullback).quasiCoherent
          ((hE s).pullback) y).mpr (h y s))
    have ha := (homMapPullbackOver_epi_iff a (universalMarkingMap E hE m s)).mpr hp
    change Epi (homMapPullbackOver a (moduleHomBundleUniversalMap
      (fun s => Marked.freeModuleSheaf X (m s)) E _ hE s)) at ha
    rw [← congrFun hu s] at ha
    change Epi ((freeModuleSheafPullbackIso g (m s)).inv ≫ _)
    exact (epi_comp_iff_of_epi _ _).mpr ha

/-- Maps to an open subscheme over the base are exactly ambient slice maps whose images lie in that
 open. -/
private def openPointEquiv (A : Over X) (U : A.left.Opens) (g : Y ⟶ X) :
    (Over.mk g ⟶ Over.mk (U.ι ≫ A.hom)) ≃
      {a : Over.mk g ⟶ A // ∀ y, a.left y ∈ U} where
  toFun a := ⟨a ≫ Over.homMk U.ι rfl, fun y => (a.left y).property⟩
  invFun a := Over.homMk
    (IsOpenImmersion.lift U.ι a.val.left (by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨a.val.left y, a.property y⟩, rfl⟩))
    (by
      change _ ≫ (U.ι ≫ A.hom) = g
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w]
      rfl)
  left_inv a := by
    apply Over.OverMorphism.ext
    apply (cancel_mono U.ι).mp
    exact IsOpenImmersion.lift_fac _ _ _
  right_inv a := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac _ _ _

/-- The actual marking scheme represents all freely chosen surjective
markings on every test scheme. -/
def markingSchemePoints (E : S → X.Modules) (hE : ∀ s, IsFiniteLocallyFreeModule (E s))
    (m : S → ℕ) (g : Y ⟶ X) :
    (Over.mk g ⟶ markingScheme E hE m) ≃
      {a : ∀ s, Marked.freeModuleSheaf Y (m s) ⟶ (Scheme.Modules.pullback g).obj (E s) //
        ∀ s, Epi (a s)} :=
  (openPointEquiv (markingHomBundle E hE m) (markingOpen E hE m) g).trans
    ((markingHomBundlePoints E hE m g).subtypeEquiv
      (fun a => (markingHomBundlePoints_epi_iff E hE m g a).symm))

/-- The classifier evaluates to the original ambient Hom-bundle point. -/
theorem markingSchemePoints_val (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ)
    (g : Y ⟶ X) (a : Over.mk g ⟶ markingScheme E hE m) :
    (markingSchemePoints E hE m g a).val =
      markingHomBundlePoints E hE m g (a ≫ markingSchemeInclusion E hE m) := rfl

/-- Finite-dimensional affine space is smooth over an arbitrary scheme base. -/
private theorem affineSpace_smooth (T : Scheme.{u}) (n : ℕ) :
    Smooth ((AffineSpace (Fin n) T) ↘ T) := by
  apply MorphismProperty.pullback_fst
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal
    (terminal.from _)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom MvPolynomial.C)),
    MorphismProperty.cancel_right_of_respectsIso (P := @Smooth),
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  change RingHom.Smooth (algebraMap (ULift.{u} ℤ) (MvPolynomial (Fin n) (ULift.{u} ℤ)))
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

/-- The ambient Hom bundle is smooth because its finite local charts are
actual affine spaces. -/
theorem markingHomBundle_smooth (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ) :
    Smooth (markingHomBundle E hE m).hom := by
  let h := moduleHomBundle_locallyTrivial
    (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE
  choose U n hx iso using h
  let cover := X.openCoverOfIsOpenCover (fun x => (U x).1) (by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  apply IsZariskiLocalAtTarget.of_openCover (P := @Smooth) cover
  intro x
  let e := (iso x).some
  haveI := affineSpace_smooth (U x).1.toScheme (n x)
  have hs : Smooth (e.hom.left ≫ ((AffineSpace (Fin (n x)) (U x).1.toScheme) ↘ (U x).1.toScheme)) :=
    inferInstance
  have he := Over.w e.hom
  change e.hom.left ≫ ((AffineSpace (Fin (n x)) (U x).1.toScheme) ↘ (U x).1.toScheme) =
    ((Over.pullback (U x).1.ι).obj (markingHomBundle E hE m)).hom at he
  rw [he] at hs
  exact hs

/-- Theorem 6.7: the freely chosen marking projection is smooth, as an
open subscheme of its actual Hom vector bundle. -/
theorem markingScheme_smooth (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ) :
    Smooth (markingScheme E hE m).hom := by
  haveI := markingHomBundle_smooth E hE m
  exact inferInstanceAs (Smooth ((markingOpen E hE m).ι ≫ (markingHomBundle E hE m).hom))

/-- Pulling back a marking uses the actual free-source and composition
constraints of module-sheaf pullback. -/
def pullMarkings (E : S → X.Modules) (m : S → ℕ) (g : Y ⟶ X) (f : Z ⟶ Y)
    (a : ∀ s, Marked.freeModuleSheaf Y (m s) ⟶ (Scheme.Modules.pullback g).obj (E s)) :
    ∀ s, Marked.freeModuleSheaf Z (m s) ⟶ (Scheme.Modules.pullback (f ≫ g)).obj (E s) :=
  fun s => (freeModuleSheafPullbackIso f (m s)).inv ≫
    (Scheme.Modules.pullback f).map (a s) ≫ (Scheme.Modules.pullbackComp f g).hom.app (E s)

omit [Finite S] in
/-- The Hom vector bundle classifier respects actual pullback of the
freely chosen markings. -/
theorem markingHomBundlePoints_natural (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ)
    (g : Y ⟶ X) (f : Z ⟶ Y) (a : Over.mk g ⟶ markingHomBundle E hE m) :
    markingHomBundlePoints E hE m (f ≫ g) (Over.homMk f rfl ≫ a) =
      pullMarkings E m g f (markingHomBundlePoints E hE m g a) := by
  have hn := moduleHomBundleHomEquiv_precomp
    (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE g f a
  funext s
  change (freeModuleSheafPullbackIso (f ≫ g) (m s)).inv ≫
    moduleHomBundleHomEquiv _ _ _ _ (f ≫ g) (Over.homMk f rfl ≫ a) s = _
  rw [hn]
  change (freeModuleSheafPullbackIso (f ≫ g) (m s)).inv ≫
      (Scheme.Modules.pullbackComp f g).inv.app (Marked.freeModuleSheaf X (m s)) ≫
      (Scheme.Modules.pullback f).map _ ≫ _ =
    (freeModuleSheafPullbackIso f (m s)).inv ≫
      (Scheme.Modules.pullback f).map ((freeModuleSheafPullbackIso g (m s)).inv ≫ _) ≫ _
  rw [Functor.map_comp]
  have hc := freeModuleSheafPullbackIso_inv_comp g f (m s)
  simp only [Category.assoc]
  have coordinate : (freeModuleSheafPullbackIso (f ≫ g) (m s)).inv ≫
      (Scheme.Modules.pullbackComp f g).inv.app (Marked.freeModuleSheaf X (m s)) =
    (freeModuleSheafPullbackIso f (m s)).inv ≫
      (Scheme.Modules.pullback f).map (freeModuleSheafPullbackIso g (m s)).inv := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp f g).hom.app _)).mp
    simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using hc.symm
  rw [reassoc_of% coordinate]

/-- On every test scheme, precomposition of represented surjective
markings agrees with actual sheaf pullback. -/
theorem markingSchemePoints_natural (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ)
    (g : Y ⟶ X) (f : Z ⟶ Y) (a : Over.mk g ⟶ markingScheme E hE m) :
    (markingSchemePoints E hE m (f ≫ g) (Over.homMk f rfl ≫ a)).val =
      pullMarkings E m g f (markingSchemePoints E hE m g a).val := by
  rw [markingSchemePoints_val, markingSchemePoints_val, Category.assoc]
  exact markingHomBundlePoints_natural E hE m g f (a ≫ markingSchemeInclusion E hE m)

/-- An arbitrary slice triangle acts on markings by actual Hom-map
pullback, with both free-source comparisons retained. -/
def pullMarkingsOver (E : S → X.Modules) (m : S → ℕ)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : ∀ s, Marked.freeModuleSheaf Y (m s) ⟶ (Scheme.Modules.pullback g).obj (E s)) :
    ∀ s, Marked.freeModuleSheaf Z (m s) ⟶ (Scheme.Modules.pullback g').obj (E s) :=
  fun s => (freeModuleSheafPullbackIso g' (m s)).inv ≫
    homMapPullbackOver t ((freeModuleSheafPullbackIso g (m s)).hom ≫ a s)

omit [Finite S] in
/-- The actual ambient classifier is natural for every morphism in the
slice category, retaining its specified triangle. -/
theorem markingHomBundlePoints_natural_over (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ markingHomBundle E hE m) :
    markingHomBundlePoints E hE m g' (t ≫ a) =
      pullMarkingsOver E m t (markingHomBundlePoints E hE m g a) := by
  have hn := moduleHomBundleHomEquiv_precomp_over
    (fun s => Marked.freeModuleSheaf X (m s)) E
    (fun s => freeModule_isFiniteLocallyFree X (m s)) hE t a
  funext s
  change (freeModuleSheafPullbackIso g' (m s)).inv ≫
    moduleHomBundleHomEquiv _ _ _ _ g' (t ≫ a) s =
      (freeModuleSheafPullbackIso g' (m s)).inv ≫
        homMapPullbackOver t ((freeModuleSheafPullbackIso g (m s)).hom ≫
          (freeModuleSheafPullbackIso g (m s)).inv ≫
            moduleHomBundleHomEquiv _ _ _ _ g a s)
  rw [hn, Iso.hom_inv_id_assoc]

/-- Naturality of the surjective-marking representation for every slice
triangle follows from the ambient Hom-bundle naturality. -/
theorem markingSchemePoints_natural_over (E : S → X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (m : S → ℕ)
    {g : Y ⟶ X} {g' : Z ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ markingScheme E hE m) :
    (markingSchemePoints E hE m g' (t ≫ a)).val =
      pullMarkingsOver E m t (markingSchemePoints E hE m g a).val := by
  rw [markingSchemePoints_val, markingSchemePoints_val, Category.assoc]
  exact markingHomBundlePoints_natural_over E hE m t (a ≫ markingSchemeInclusion E hE m)

/-- A coordinate projection from a larger free sheaf to a smaller one;
extra named generators go to zero. -/
def freeMarkingProjection (T : Scheme.{u}) (m n : ℕ) :
    Marked.freeModuleSheaf T m ⟶ Marked.freeModuleSheaf T n := by
  classical
  exact Cofan.IsColimit.desc
    (SheafOfModules.isColimitFreeCofan (R := T.ringCatSheaf) (ULift.{u} (Fin m)))
    (fun i => if h : i.down.val < n then
      SheafOfModules.ιFree (R := T.ringCatSheaf) (⟨⟨i.down.val, h⟩⟩ : ULift.{u} (Fin n))
      else 0)

/-- The actual free projection sends each named source coordinate to
the matching target coordinate, and sends surplus coordinates to zero. -/
theorem ι_freeMarkingProjection (T : Scheme.{u}) (m n : ℕ)
    (i : ULift.{u} (Fin m)) :
    SheafOfModules.ιFree (R := T.ringCatSheaf) i ≫ freeMarkingProjection T m n =
      if h : i.down.val < n then
        SheafOfModules.ιFree (R := T.ringCatSheaf)
          (⟨⟨i.down.val, h⟩⟩ : ULift.{u} (Fin n)) else 0 := by
  classical
  exact Cofan.IsColimit.fac
    (SheafOfModules.isColimitFreeCofan (R := T.ringCatSheaf) (ULift.{u} (Fin m))) _ i

/-- The first coordinates split the actual free projection when the
number of marking generators is at least the rank. -/
theorem freeMarkingProjection_epi (T : Scheme.{u}) {m n : ℕ} (h : n ≤ m) :
    Epi (freeMarkingProjection T m n) := by
  classical
  let inclusion : Marked.freeModuleSheaf T n ⟶ Marked.freeModuleSheaf T m :=
    SheafOfModules.freeMap (R := T.ringCatSheaf)
      (fun i : ULift.{u} (Fin n) => (⟨i.down.castLE h⟩ : ULift.{u} (Fin m)))
  have split_identity : inclusion ≫ freeMarkingProjection T m n = 𝟙 _ := by
    apply Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := T.ringCatSheaf) (ULift.{u} (Fin n)))
    intro i
    change (SheafOfModules.ιFree (R := T.ringCatSheaf) i) ≫ _ = _
    have hi : SheafOfModules.ιFree (R := T.ringCatSheaf) i ≫ inclusion =
        SheafOfModules.ιFree (R := T.ringCatSheaf)
          (⟨i.down.castLE h⟩ : ULift.{u} (Fin m)) :=
      SheafOfModules.ιFree_freeMap (R := T.ringCatSheaf)
        (fun j : ULift.{u} (Fin n) => (⟨j.down.castLE h⟩ : ULift.{u} (Fin m))) i
    rw [← Category.assoc, hi]
    rw [ι_freeMarkingProjection]
    simp only [Fin.val_castLE, dif_pos i.down.isLt, SheafOfModules.freeCofan_inj]
    exact (Category.comp_id (SheafOfModules.ιFree (R := T.ringCatSheaf) i)).symm
  letI : IsSplitEpi (freeMarkingProjection T m n) := IsSplitEpi.mk' ⟨inclusion, split_identity⟩
  infer_instance

/-- Theorem 6.7: local frames and a split coordinate projection give a
point of the actual marking scheme over each base point. -/
theorem markingScheme_surjective {k : Type u} [CommRing k] {sig : Signature.{u}}
    [Finite sig.SortType] (P : AffineLawPresentation k sig) (rank m : sig.SortType → ℕ)
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (hm : ∀ s, rank s ≤ m s) :
    Surjective (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) m).hom := by
  constructor
  intro x
  obtain ⟨U, hx, ⟨frame⟩⟩ := exists_simultaneous_frames P rank E x
  let a : ∀ s, Marked.freeModuleSheaf U.toScheme (m s) ⟶
      (Scheme.Modules.pullback U.ι).obj (E.obj.carrier s) :=
    fun s => freeMarkingProjection U.toScheme (m s) (rank s) ≫ (frame s).hom
  have ha (s) : Epi (a s) := by
    haveI := freeMarkingProjection_epi U.toScheme (hm s)
    exact inferInstanceAs (Epi (freeMarkingProjection U.toScheme (m s) (rank s) ≫ (frame s).hom))
  let z := (markingSchemePoints E.obj.carrier (fun s => (E.property.1 s).1) m U.ι).symm ⟨a, ha⟩
  refine ⟨z.left ⟨x, hx⟩, ?_⟩
  change (z.left ≫ (markingScheme E.obj.carrier (fun s => (E.property.1 s).1) m).hom) ⟨x, hx⟩ = x
  rw [Over.w z]
  rfl

end
end SHIGURE.RealizationFamilies.Quotient
