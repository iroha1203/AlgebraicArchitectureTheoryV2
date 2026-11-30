import Formal.SHIGURE.Part2.MinimalScheme.GeometryCore

/-!
# Uniqueness of the Grassmann presentation

This file proves the fully faithful part of Theorem 6.12 from the actual
universal quotients and observations. The hypotheses are the finite input,
operation, observation, and rank data of §6.6; no representation certificate
is supplied as an argument.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent
open scoped BigOperators

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u}
variable {X Y : Scheme.{u}} {p q : S → ℕ}
variable {k : Type u} [CommRing k]

/-- API for the actual Grassmann equivalence: an isomorphism of its pulled
quotients that preserves the named projection determines the same point. -/
theorem grassmannHom_eq_of_quotientIso (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f g : T ⟶ grassmannian k J n)
    (e : (Scheme.Modules.pullback f.left).obj (grassmannUniversalQuotient k J n) ≅
      (Scheme.Modules.pullback g.left).obj (grassmannUniversalQuotient k J n))
    (h : grassmannProjectionPullback k J n T f ≫ e.hom =
      grassmannProjectionPullback k J n T g) : f = g := by
  apply (grassmannHomEquiv k J n T).injective
  apply Subtype.ext
  change kernelSubobject (grassmannProjectionPullback k J n T f) =
    kernelSubobject (grassmannProjectionPullback k J n T g)
  rw [← h, kernelSubobject_comp_mono]

/-- Pullback of an actual word-source map commutes with target composition. -/
@[reassoc] theorem boundedInputMapPullback_comp_target (f : Y ⟶ X)
    (s : S) (d : ℕ) {M N : X.Modules}
    (r : boundedInputModule X Op p s d ⟶ M) (a : M ⟶ N) :
    boundedInputMapPullback f Op p s d r ≫ (Scheme.Modules.pullback f).map a =
      boundedInputMapPullback f Op p s d (r ≫ a) := by
  change ((boundedInputModulePullbackIso f Op p s d).inv ≫
      (Scheme.Modules.pullback f).map r) ≫ (Scheme.Modules.pullback f).map a = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

/-- Abstract three-stage pullback coherence for actual word-source maps.
Keeping this calculation generic avoids expanding concrete glued schemes. -/
private theorem boundedInputMapPullback_triple {Z W : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Z ⟶ W) (s : S) (d : ℕ)
    {M : W.Modules} (r : boundedInputModule W Op p s d ⟶ M) :
    boundedInputMapPullback f Op p s d
      (boundedInputMapPullback g Op p s d (boundedInputMapPullback h Op p s d r)) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M =
    boundedInputMapPullback (f ≫ g ≫ h) Op p s d r := by
  rw [boundedInputMapPullback_comp_target_assoc, boundedInputMapPullback_comp,
    boundedInputMapPullback_comp]

/-- Abstract transport of an established word-source comparison through
another actual pullback, with the composition constraint retained. -/
private theorem boundedInputMapPullback_transport {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (s : S) (d : ℕ) {M : X.Modules} {N : Z.Modules}
    (r : boundedInputModule X Op p s d ⟶ M) (v : boundedInputModule Z Op p s d ⟶ N)
    (e : M ≅ (Scheme.Modules.pullback g).obj N)
    (he : r ≫ e.hom = boundedInputMapPullback g Op p s d v) :
    boundedInputMapPullback f Op p s d r ≫ (Scheme.Modules.pullback f).map e.hom ≫
      (Scheme.Modules.pullbackComp f g).hom.app N =
    boundedInputMapPullback (f ≫ g) Op p s d v := by
  rw [boundedInputMapPullback_comp_target_assoc, he, boundedInputMapPullback_comp]

variable [Fintype S] [∀ s t, Finite (Op s t)]

/-- The actual composite from the observation bundle to its Grassmann product. -/
def observationGrassmannBase (p q n : S → ℕ) :
    (observationBundle k Op p q n).left ⟶ (grassmannProduct k Op p n).left :=
  (observationBundle k Op p q n).hom ≫
    (operationZeroSpace k Op p n).hom ≫ (shortReachOpen k Op p n).ι

/-- Canonical carrier flattening for the actual three-stage geometric pullback. -/
def observationGrassmannStateIso (p q n : S → ℕ) (s : S) :
    (observationSystem k Op p q n).carrier s ≅
      (Scheme.Modules.pullback (observationGrassmannBase (k := k) (Op := Op) p q n)).obj
        (grassmannState k Op p n s) :=
  (Scheme.Modules.pullback (observationBundle k Op p q n).hom).mapIso
    ((Scheme.Modules.pullbackComp (operationZeroSpace k Op p n).hom
      (shortReachOpen k Op p n).ι).app (grassmannState k Op p n s)) ≪≫
  (Scheme.Modules.pullbackComp (observationBundle k Op p q n).hom
    ((operationZeroSpace k Op p n).hom ≫ (shortReachOpen k Op p n).ι)).app
      (grassmannState k Op p n s)

/-- The universal observation system's long reachability retains the actual
universal Grassmann quotient through all geometric pullbacks. -/
theorem observationGrassmannStateIso_longReach (p q n : S → ℕ) (s : S) :
    boundedWordReachMap (observationSystem k Op p q n) s (wordBound n + 1) ≫
      (observationGrassmannStateIso (k := k) (Op := Op) p q n s).hom =
    boundedInputMapPullback (observationGrassmannBase (k := k) (Op := Op) p q n)
      Op p s (wordBound n + 1) (grassmannLongProjection k Op p n s) := by
  rw [observationSystem_longReach]
  exact boundedInputMapPullback_triple (observationBundle k Op p q n).hom
    (operationZeroSpace k Op p n).hom (shortReachOpen k Op p n).ι s (wordBound n + 1)
      (grassmannLongProjection k Op p n s)

/-- The flattened actual Grassmann-state comparison on a test scheme. -/
def observationGrassmannTestIso (p q n : S → ℕ)
    (f : X ⟶ (observationBundle k Op p q n).left) (s : S) :
    (pullbackSystem f (observationSystem k Op p q n)).carrier s ≅
      (Scheme.Modules.pullback (f ≫ observationGrassmannBase (k := k) (Op := Op) p q n)).obj
        (grassmannState k Op p n s) :=
  (Scheme.Modules.pullback f).mapIso (observationGrassmannStateIso (k := k) (Op := Op) p q n s) ≪≫
    (Scheme.Modules.pullbackComp f (observationGrassmannBase (k := k) (Op := Op) p q n)).app
      (grassmannState k Op p n s)

/-- Every pulled universal long reach map remains the actual Grassmann quotient. -/
theorem observationGrassmannTestIso_longReach (p q n : S → ℕ)
    (f : X ⟶ (observationBundle k Op p q n).left) (s : S) :
    boundedWordReachMap (pullbackSystem f (observationSystem k Op p q n)) s (wordBound n + 1) ≫
      (observationGrassmannTestIso (k := k) (Op := Op) p q n f s).hom =
    boundedInputMapPullback (f ≫ observationGrassmannBase (k := k) (Op := Op) p q n)
      Op p s (wordBound n + 1) (grassmannLongProjection k Op p n s) := by
  rw [boundedWordReachMap_pullback]
  exact boundedInputMapPullback_transport f
    (observationGrassmannBase (k := k) (Op := Op) p q n) s (wordBound n + 1)
    (boundedWordReachMap (observationSystem k Op p q n) s (wordBound n + 1))
    (grassmannLongProjection k Op p n s)
    (observationGrassmannStateIso (k := k) (Op := Op) p q n s)
    (observationGrassmannStateIso_longReach p q n s)

/-- API for the Grassmann product: its actual universal long-word quotients
determine the scheme point, independently of quotient presentations. -/
theorem grassmannProduct_eq_of_longProjectionIso (p n : S → ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f g : T ⟶ grassmannProduct k Op p n)
    (e : ∀ s, (Scheme.Modules.pullback f.left).obj (grassmannState k Op p n s) ≅
      (Scheme.Modules.pullback g.left).obj (grassmannState k Op p n s))
    (h : ∀ s, boundedInputMapPullback f.left Op p s (wordBound n + 1)
        (grassmannLongProjection k Op p n s) ≫ (e s).hom =
      boundedInputMapPullback g.left Op p s (wordBound n + 1)
        (grassmannLongProjection k Op p n s)) : f = g := by
  apply Pi.hom_ext
  intro s
  let factors := fun t => grassmannian k
    (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)
  let π := (Pi.π factors s).left
  let J := MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)
  let Q := grassmannUniversalQuotient k J (n s)
  let c := Scheme.Modules.pullbackComp f.left π
  let d := Scheme.Modules.pullbackComp g.left π
  apply grassmannHom_eq_of_quotientIso J (n s) T (f ≫ Pi.π factors s)
    (g ≫ Pi.π factors s) ((c.app Q).symm ≪≫ e s ≪≫ d.app Q)
  have hf := inputCoordinateProjection_pullback_comp f.left π (f.left ≫ π) rfl
    Op p s (wordBound n + 1) (grassmannUniversalProjection k J (n s)) (Iso.refl _)
  have hg := inputCoordinateProjection_pullback_comp g.left π (g.left ≫ π) rfl
    Op p s (wordBound n + 1) (grassmannUniversalProjection k J (n s)) (Iso.refl _)
  have hf' : boundedInputMapPullback f.left Op p s (wordBound n + 1)
      (grassmannLongProjection k Op p n s) ≫ (c.app Q).hom =
      (inputCoordinateSheafIso T.left Op p s (wordBound n + 1)).hom ≫
        grassmannProjectionPullback k J (n s) T (f ≫ Pi.π factors s) := by
    simpa only [modulePullbackFactorIso, Iso.trans_hom, Iso.refl_hom,
      Scheme.Modules.pullbackCongr, eqToIso_refl, NatTrans.id_app,
      Category.comp_id] using hf
  have hg' : boundedInputMapPullback g.left Op p s (wordBound n + 1)
      (grassmannLongProjection k Op p n s) ≫ (d.app Q).hom =
      (inputCoordinateSheafIso T.left Op p s (wordBound n + 1)).hom ≫
        grassmannProjectionPullback k J (n s) T (g ≫ Pi.π factors s) := by
    simpa only [modulePullbackFactorIso, Iso.trans_hom, Iso.refl_hom,
      Scheme.Modules.pullbackCongr, eqToIso_refl, NatTrans.id_app,
      Category.comp_id] using hg
  apply (cancel_epi (inputCoordinateSheafIso T.left Op p s (wordBound n + 1)).hom).1
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← reassoc_of% hf', Iso.hom_inv_id_assoc, ← Category.assoc,
    h s, hg']

/-- An actual isomorphism of pulled observation systems fixes their
Grassmann-product point, by the long input-word quotient equations. -/
theorem observationGrassmannBase_eq_of_iso (p q n : S → ℕ)
    (T : Over (Spec (CommRingCat.of k)))
    (f g : T ⟶ Over.mk (observationBaseMap k Op p q n))
    (e : pullbackSystem f.left (observationSystem k Op p q n) ≅
      pullbackSystem g.left (observationSystem k Op p q n)) :
    f.left ≫ observationGrassmannBase (k := k) (Op := Op) p q n =
      g.left ≫ observationGrassmannBase (k := k) (Op := Op) p q n := by
  let F : T ⟶ grassmannProduct k Op p n :=
    Over.homMk (f.left ≫ observationGrassmannBase (k := k) (Op := Op) p q n) (by
      simpa only [observationGrassmannBase, observationBaseMap, shortReachSpace,
        Category.assoc] using Over.w f)
  let G : T ⟶ grassmannProduct k Op p n :=
    Over.homMk (g.left ≫ observationGrassmannBase (k := k) (Op := Op) p q n) (by
      simpa only [observationGrassmannBase, observationBaseMap, shortReachSpace,
        Category.assoc] using Over.w g)
  have h : F = G := by
    apply grassmannProduct_eq_of_longProjectionIso p n T F G
      (fun s => (observationGrassmannTestIso (k := k) (Op := Op) p q n f.left s).symm ≪≫
        (LinearSystem.carrierFunctor s).mapIso e ≪≫
          observationGrassmannTestIso (k := k) (Op := Op) p q n g.left s)
    intro s
    have hf := observationGrassmannTestIso_longReach (k := k) (Op := Op) p q n f.left s
    have hg := observationGrassmannTestIso_longReach (k := k) (Op := Op) p q n g.left s
    change boundedInputMapPullback (f.left ≫ observationGrassmannBase (k := k) (Op := Op) p q n)
      Op p s (wordBound n + 1) (grassmannLongProjection k Op p n s) ≫
      ((observationGrassmannTestIso (k := k) (Op := Op) p q n f.left s).inv ≫
        e.hom.onSort s ≫ (observationGrassmannTestIso (k := k) (Op := Op) p q n g.left s).hom) =
      boundedInputMapPullback (g.left ≫ observationGrassmannBase (k := k) (Op := Op) p q n)
        Op p s (wordBound n + 1) (grassmannLongProjection k Op p n s)
    rw [← hf]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, e.hom.boundedWordReachMap_comm, hg]
  exact congrArg (fun z : T ⟶ grassmannProduct k Op p n => z.left) h

/-- The closed operation equations and short-reachability open make the
operation-base point unique once its Grassmann-product point is fixed. -/
theorem observationOperationBase_eq_of_iso (p q n : S → ℕ)
    (T : Over (Spec (CommRingCat.of k)))
    (f g : T ⟶ Over.mk (observationBaseMap k Op p q n))
    (e : pullbackSystem f.left (observationSystem k Op p q n) ≅
      pullbackSystem g.left (observationSystem k Op p q n)) :
    f.left ≫ (observationBundle k Op p q n).hom =
      g.left ≫ (observationBundle k Op p q n).hom := by
  letI := operationZeroSpace_closed k Op p n
  apply (cancel_mono (operationZeroSpace k Op p n).hom).1
  apply (cancel_mono (shortReachOpen k Op p n).ι).1
  simpa only [observationGrassmannBase, Category.assoc] using
    observationGrassmannBase_eq_of_iso p q n T f g e

/-- The observation-bundle point's canonical carrier comparison also retains
the actual short-word quotient on its fixed operation base. -/
theorem observationPoint_shortReach (p q n : S → ℕ)
    (b : X ⟶ (operationZeroSpace k Op p n).left)
    (a : Over.mk b ⟶ observationBundle k Op p q n) (s : S) :
    boundedWordReachMap (pullbackSystem a.left (observationSystem k Op p q n))
        s (wordBound n) ≫
      (modulePullbackFactorIso a.left (observationBundle k Op p q n).hom b
        (Over.w a) (operationState k Op p n s) (Iso.refl _)).hom =
    boundedInputMapPullback b Op p s (wordBound n) (operationShortProjection k Op p n s) := by
  rw [boundedWordReachMap_pullback, observationSystem_reach]
  change boundedInputMapPullback a.left Op p s (wordBound n)
      (boundedInputMapPullback (observationBundle k Op p q n).hom Op p s (wordBound n)
        (operationShortProjection k Op p n s)) ≫ _ = _
  simpa only [Iso.refl_hom, Category.comp_id] using
    boundedInputMapPullback_comp_congr a.left (observationBundle k Op p q n).hom b
      (Over.w a) Op p s (wordBound n) (operationShortProjection k Op p n s) (Iso.refl _)

/-- Read an output map through a factored pullback while its three scheme maps
and the module are still arbitrary. -/
private theorem output_via_comparison {Z : Scheme.{u}} (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z)
    (w : f ≫ g = h) (M : Z.Modules) {N : Y.Modules}
    (v : (Scheme.Modules.pullback h).obj M ⟶ N)
    (r : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶ N)
    (hr : r = (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.pullbackCongr w).hom.app M ≫ v) :
    r = (modulePullbackFactorIso f g h w M (Iso.refl _)).hom ≫ v := by
  subst h
  simpa only [modulePullbackFactorIso, Iso.trans_hom, Iso.refl_hom,
    Category.comp_id, Category.assoc] using hr

/-- The canonical fixed-base carrier comparison retains the point's actual
output map, by the observation vector bundle's universal property. -/
theorem observationPoint_observe (p q n : S → ℕ)
    (b : X ⟶ (operationZeroSpace k Op p n).left)
    (a : Over.mk b ⟶ observationBundle k Op p q n) (s : S) :
    (pullbackSystem a.left (observationSystem k Op p q n)).observe s =
      (modulePullbackFactorIso a.left (observationBundle k Op p q n).hom b
        (Over.w a) (operationState k Op p n s) (Iso.refl _)).hom ≫
        observationBundleHomEquiv k Op p q n X b a s := by
  exact output_via_comparison a.left (observationBundle k Op p q n).hom b (Over.w a)
    (operationState k Op p n s) (observationBundleHomEquiv k Op p q n X b a s) _
    (observationBundleHomEquiv_universal k Op p q n X b a s)

/-- Actual isomorphisms of pulled observation systems determine the same
bundle point when the source's short input-word map is epimorphic. This API
uses reachability as a mathematical hypothesis, later generated by minimality. -/
theorem observationPoint_eq_of_iso (p q n : S → ℕ)
    (b : X ⟶ (operationZeroSpace k Op p n).left)
    (a c : Over.mk b ⟶ observationBundle k Op p q n)
    (e : pullbackSystem a.left (observationSystem k Op p q n) ≅
      pullbackSystem c.left (observationSystem k Op p q n))
    (hreach : ∀ s, Epi (boundedWordReachMap
      (pullbackSystem a.left (observationSystem k Op p q n)) s (wordBound n))) : a = c := by
  apply (observationBundleHomEquiv k Op p q n X b).injective
  funext s
  let ea := modulePullbackFactorIso a.left (observationBundle k Op p q n).hom b
    (Over.w a) (operationState k Op p n s) (Iso.refl _)
  let ec := modulePullbackFactorIso c.left (observationBundle k Op p q n).hom b
    (Over.w c) (operationState k Op p n s) (Iso.refl _)
  have carrier : e.hom.onSort s ≫ ec.hom = ea.hom := by
    letI := hreach s
    apply (cancel_epi (boundedWordReachMap
      (pullbackSystem a.left (observationSystem k Op p q n)) s (wordBound n))).1
    rw [← Category.assoc, e.hom.boundedWordReachMap_comm,
      observationPoint_shortReach p q n b c s, observationPoint_shortReach p q n b a s]
  have output := e.hom.observe_comm s
  rw [observationPoint_observe p q n b c s, observationPoint_observe p q n b a s,
    ← Category.assoc] at output
  change (e.hom.onSort s ≫ ec.hom) ≫ _ = ea.hom ≫ _ at output
  rw [carrier] at output
  exact ((cancel_epi ea.hom).1 output).symm

/-- The actual observation system distinguishes its coefficient-preserving
points whenever its pulled short input-word map is epimorphic. -/
theorem observationMap_eq_of_iso (p q n : S → ℕ)
    (T : Over (Spec (CommRingCat.of k)))
    (f g : T ⟶ Over.mk (observationBaseMap k Op p q n))
    (e : pullbackSystem f.left (observationSystem k Op p q n) ≅
      pullbackSystem g.left (observationSystem k Op p q n))
    (hreach : ∀ s, Epi (boundedWordReachMap
      (pullbackSystem f.left (observationSystem k Op p q n)) s (wordBound n))) : f = g := by
  have base := observationOperationBase_eq_of_iso p q n T f g e
  let a : Over.mk (f.left ≫ (observationBundle k Op p q n).hom) ⟶ observationBundle k Op p q n :=
    Over.homMk f.left rfl
  let c : Over.mk (f.left ≫ (observationBundle k Op p q n).hom) ⟶ observationBundle k Op p q n :=
    Over.homMk g.left base.symm
  have h : a = c := observationPoint_eq_of_iso p q n _ a c e hreach
  exact Over.OverMorphism.ext (congrArg (fun z => z.left) h)

/-- The actual open and closed map from the minimal scheme to its observation bundle. -/
def minimalToObservation (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    (minimalScheme P p q n).left ⟶ (observationBundle k Op p q n).left :=
  (dualObservationOpen P p q n).ι ≫ (linearLawSpace P p q n).hom

/-- Flattening the actual two restrictions identifies the universal minimal
system with the pulled observation system. -/
def minimalToObservationIso (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    universalMinimalSystem P p q n ≅
      pullbackSystem (minimalToObservation P p q n) (observationSystem k Op p q n) :=
  LinearSystem.pullbackCompIso (linearLawSpace P p q n).hom
    (dualObservationOpen P p q n).ι (observationSystem k Op p q n)

/-- The same actual system comparison after pullback to any test scheme. -/
def minimalToObservationTestIso (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (f : X ⟶ (minimalScheme P p q n).left) :
    pullbackSystem f (universalMinimalSystem P p q n) ≅
      pullbackSystem (f ≫ minimalToObservation P p q n) (observationSystem k Op p q n) :=
  (LinearSystem.pullbackFunctor f).mapIso (minimalToObservationIso P p q n) ≪≫
    LinearSystem.pullbackCompIso (minimalToObservation P p q n) f (observationSystem k Op p q n)

/-- Theorem 6.12, uniqueness: actual isomorphisms between pulled universal
minimal systems determine equality of their representing scheme morphisms.
Minimality supplies the finite reachability used in the geometric argument. -/
theorem universalMinimalSystem_map_eq_of_iso (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (f g : T ⟶ minimalScheme P p q n)
    (e : pullbackSystem f.left (universalMinimalSystem P p q n) ≅
      pullbackSystem g.left (universalMinimalSystem P p q n)) : f = g := by
  let F : T ⟶ Over.mk (observationBaseMap k Op p q n) :=
    Over.homMk (f.left ≫ minimalToObservation P p q n) (by
      simpa only [minimalToObservation, minimalScheme, lawBaseMap, Category.assoc] using Over.w f)
  let G : T ⟶ Over.mk (observationBaseMap k Op p q n) :=
    Over.homMk (g.left ≫ minimalToObservation P p q n) (by
      simpa only [minimalToObservation, minimalScheme, lawBaseMap, Category.assoc] using Over.w g)
  let cF := minimalToObservationTestIso P p q n f.left
  let cG := minimalToObservationTestIso P p q n g.left
  have same : F = G := by
    apply observationMap_eq_of_iso p q n T F G (cF.symm ≪≫ e ≪≫ cG)
    have property := universalMinimalSystem_property P p q n hpositive
    have rank : HasRanks (pullbackSystem F.left (observationSystem k Op p q n)) n :=
      fun s => ((property.1.pullback f.left) s).ofIso ((LinearSystem.carrierFunctor s).mapIso cF)
    have minimal := LinearSystem.isMinimal_of_iso cF
      (IsMinimal.pullback f.left property.1 property.2.2)
    exact ((isMinimal_iff_bounded _ n rank hpositive).mp minimal).1
  letI := linearLawSpace_closed P p q n
  apply Over.OverMorphism.ext
  apply (cancel_mono (dualObservationOpen P p q n).ι).1
  apply (cancel_mono (linearLawSpace P p q n).hom).1
  simpa only [minimalToObservation, Category.assoc] using
    congrArg (fun z : T ⟶ Over.mk (observationBaseMap k Op p q n) => z.left) same

/-- Theorem 6.12, faithfulness: the represented source has subsingleton
morphism types, as a discrete category of actual scheme morphisms. -/
theorem universalPullbackFunctor_faithful (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    (universalPullbackFunctor P p q n hpositive T).Faithful where
  map_injective := fun {_ _} {f g} _ => Subsingleton.elim f g

/-- Theorem 6.12, fullness: the actual isomorphism carried by a core morphism
fixes its two representing points by the geometric uniqueness theorem. -/
theorem universalPullbackFunctor_full (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    (universalPullbackFunctor P p q n hpositive T).Full where
  map_surjective := by
    intro a b f
    have h : a.as = b.as := universalMinimalSystem_map_eq_of_iso P p q n hpositive T a.as b.as
      ((minimalRealizationProperty (p := p) (q := q) P n T.hom).ι.mapIso f.iso)
    refine ⟨Discrete.eqToHom h, ?_⟩
    apply Core.hom_ext
    exact Subsingleton.elim _ _

/-- The fully faithful structure on the actual universal-pullback functor,
generated from its proved fullness and faithfulness in Theorem 6.12. -/
def universalPullbackFunctor_fullyFaithful (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    (universalPullbackFunctor P p q n hpositive T).FullyFaithful := by
  letI := universalPullbackFunctor_full P p q n hpositive T
  letI := universalPullbackFunctor_faithful P p q n hpositive T
  exact Functor.FullyFaithful.ofFullyFaithful _

end

end SHIGURE.MinimalScheme
