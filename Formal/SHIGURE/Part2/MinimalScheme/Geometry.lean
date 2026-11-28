import Formal.SHIGURE.Part2.MinimalScheme.GeometryClassifier
import Formal.SHIGURE.Part2.MinimalScheme.GeometryFullyFaithful

/-! # Universal representation of minimal realizations

The universal realization on the Grassmann construction gives an equivalence
with the groupoid of minimal realizations on every test scheme. Its actual
pullback comparisons give naturality for test morphisms.

## Implementation notes

For an arbitrary coefficient-ring map, the pulled-back universal realization
and the universal realization for the changed written Laws classify each other.
Uniqueness of their classifying maps gives the scheme isomorphism from the
actual fiber product, together with its universal-realization comparison.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent
open scoped BigOperators

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u}
variable {X Y : Scheme.{u}} {p q : S → ℕ}
variable {k R : Type u} [CommRing k] [CommRing R]
variable [Fintype S] [∀ s t, Finite (Op s t)]

/-- Theorem 6.12: the actual universal-pullback functor is an equivalence on every test scheme. -/
theorem universalPullbackFunctor_isEquivalence (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    (universalPullbackFunctor P p q n hpositive T).IsEquivalence where
  faithful := universalPullbackFunctor_faithful P p q n hpositive T
  full := universalPullbackFunctor_full P p q n hpositive T
  essSurj := universalPullbackFunctor_essSurj P p q n hpositive T

/-- Theorem 6.12's groupoid equivalence is the one induced by actual universal pullback. -/
def minimalRepresentationEquivalence (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    Discrete (T ⟶ minimalScheme P p q n) ≌ Core (MinimalRealization P p q n T.hom) := by
  letI := universalPullbackFunctor_isEquivalence P p q n hpositive T
  exact (universalPullbackFunctor P p q n hpositive T).asEquivalence

/-- The established universal-pullback equivalence classifies each actual minimal realization. -/
def minimalClassifyingMap (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) : T ⟶ minimalScheme P p q n :=
  ((minimalRepresentationEquivalence P p q n hpositive T).inverse.obj (Core.mk A)).as

/-- The counit is the actual structure-preserving system isomorphism for the classifying map. -/
def minimalClassifyingIso (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    pullbackSystem (minimalClassifyingMap P p q n hpositive T A).left
      (universalMinimalSystem P p q n) ≅ A.obj :=
  (minimalRealizationProperty (p := p) (q := q) P n T.hom).ι.mapIso
    (((minimalRepresentationEquivalence P p q n hpositive T).counitIso.app (Core.mk A)).hom.iso)

/-- The actual universal realization distinguishes representing morphisms up to their actual system isomorphisms. -/
theorem minimalRepresentingMap_eq_of_iso (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (f g : T ⟶ minimalScheme P p q n)
    (e : pullbackSystem f.left (universalMinimalSystem P p q n) ≅
      pullbackSystem g.left (universalMinimalSystem P p q n)) : f = g := by
  let E := minimalRepresentationEquivalence P p q n hpositive T
  let h : E.functor.obj (Discrete.mk f) ≅ E.functor.obj (Discrete.mk g) :=
    Core.isoMk ((minimalRealizationProperty (p := p) (q := q) P n T.hom).isoMk e)
  exact Discrete.eq_of_hom (E.functor.preimage h.hom)

/-- Precomposition of actual morphisms to the representing scheme. -/
def representedPrecompose (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) :
    Discrete (T ⟶ minimalScheme P p q n) ⥤ Discrete (T' ⟶ minimalScheme P p q n) :=
  Discrete.functor (fun g => Discrete.mk (f ≫ g))

/-- Minimal-realization pullback, with the actual slice triangle identifying coefficient base maps. -/
def minimalCorePullback (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) :
    Core (MinimalRealization P p q n T.hom) ⥤ Core (MinimalRealization P p q n T'.hom) := by
  let F : MinimalRealization P p q n T.hom ⥤ MinimalRealization P p q n T'.hom :=
    (minimalRealizationProperty (p := p) (q := q) P n T'.hom).lift
      ((minimalRealizationProperty (p := p) (q := q) P n T.hom).ι ⋙
        LinearSystem.pullbackFunctor f.left)
      (fun A => ⟨A.property.1.pullback f.left, (Over.w f) ▸ A.property.2.1.pullback f.left,
        IsMinimal.pullback f.left A.property.1 A.property.2.2⟩)
  exact F.core

/-- Theorem 6.12: the universal-pullback equivalences are natural for every test-scheme morphism. -/
def minimalRepresentationNaturality (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) :
    universalPullbackFunctor P p q n hpositive T ⋙ minimalCorePullback P p q n f ≅
      representedPrecompose P p q n f ⋙ universalPullbackFunctor P p q n hpositive T' := by
  apply Discrete.natIso
  intro h
  exact Core.isoMk
    ((minimalRealizationProperty (p := p) (q := q) P n T'.hom).isoMk
      (LinearSystem.pullbackCompIso h.as.left f.left (universalMinimalSystem P p q n)))

/-- Change the written scalar coefficients while retaining every typed primitive and finite expression. -/
def LinearExpression.mapScalars {k' : Type u} [CommRing k'] (c : k →+* k') :
    {a b : LinearPort S} → LinearExpression k Op a b → LinearExpression k' Op a b
  | _, _, .zero => .zero
  | _, _, .id a => .id a
  | _, _, .input s => .input s
  | _, _, .operation e => .operation e
  | _, _, .observe s => .observe s
  | _, _, .add f g => .add (f.mapScalars c) (g.mapScalars c)
  | _, _, .smul a f => .smul (c a) (f.mapScalars c)
  | _, _, .comp f g => .comp (f.mapScalars c) (g.mapScalars c)

/-- Change coefficients in the entire small family of written Laws, without dropping equations. -/
def LinearLawPresentation.mapScalars {k' : Type u} [CommRing k'] (P : LinearLawPresentation k Op) (c : k →+* k') :
    LinearLawPresentation k' Op where
  Index := P.Index
  law i := ⟨(P.law i).source, (P.law i).target,
    (P.law i).left.mapScalars c, (P.law i).right.mapScalars c⟩

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Changing the written coefficients agrees with composition of the actual coefficient homomorphisms. -/
theorem evaluateLinearExpression_mapScalars {k' : Type u} [CommRing k']
    (E : S → ModuleCat.{u} R)
    (A : MinimalRing.LinearSystem (R := R) Op (fun s => E s) (fun s => Fin (p s) → R))
    (observe : ∀ s, E s →ₗ[R] (Fin (q s) → R)) (c : k →+* k') (d : k' →+* R)
    {a b : LinearPort S} (e : LinearExpression k Op a b) :
    evaluateLinearExpression E A observe d (e.mapScalars c) =
      evaluateLinearExpression E A observe (d.comp c) e := by
  induction e <;> simp_all [LinearExpression.mapScalars, evaluateLinearExpression]

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Changing the coefficient spectrum composes the actual coefficient homomorphism on every open. -/
theorem sectionBaseMap_comp_specMap {k' : Type u} [CommRing k']
    (b : X ⟶ Spec (CommRingCat.of k')) (c : k →+* k') (U : X.Opens) :
    RealizationFamilies.sectionBaseMap (b ≫ Spec.map (CommRingCat.ofHom c)) U =
      (RealizationFamilies.sectionBaseMap b U).comp c := by
  ext r
  have scalar := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom c)) r
  change X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
      (b.appTop ((Spec.map (CommRingCat.ofHom c)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r))) =
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
      (b.appTop ((Scheme.ΓSpecIso (CommRingCat.of k')).inv (c r)))
  exact congrArg (fun z => X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (b.appTop z)) scalar.symm

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Written coefficient change preserves exactly the actual complete family of Law equations. -/
theorem satisfiesLinearLaws_mapScalars_iff {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (c : k →+* k')
    (b : X ⟶ Spec (CommRingCat.of k')) (A : LinearSystem X Op p q) :
    SatisfiesLinearLaws (P.mapScalars c) b A ↔
      SatisfiesLinearLaws P (b ≫ Spec.map (CommRingCat.ofHom c)) A := by
  constructor <;> intro h U i <;>
    simpa only [LinearLawPresentation.mapScalars, evaluateLinearExpression_mapScalars,
      sectionBaseMap_comp_specMap] using h U i

/-- Changing written coefficients gives an actual identity-on-systems equivalence of minimal-realization categories. -/
def minimalRealizationMapScalarsEquivalence {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ) (c : k →+* k')
    (b : X ⟶ Spec (CommRingCat.of k')) :
    MinimalRealization (P.mapScalars c) p q n b ≌
      MinimalRealization P p q n (b ≫ Spec.map (CommRingCat.ofHom c)) := by
  let P₀ := minimalRealizationProperty (p := p) (q := q) (P.mapScalars c) n b
  let P₁ := minimalRealizationProperty (p := p) (q := q) P n (b ≫ Spec.map (CommRingCat.ofHom c))
  let F := ObjectProperty.ιOfLE (P := P₀) (P' := P₁) (fun A h =>
    ⟨h.1, (satisfiesLinearLaws_mapScalars_iff P c b A).mp h.2.1, h.2.2⟩)
  let G := ObjectProperty.ιOfLE (P := P₁) (P' := P₀) (fun A h =>
    ⟨h.1, (satisfiesLinearLaws_mapScalars_iff P c b A).mpr h.2.1, h.2.2⟩)
  refine CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun A => P₀.isoMk (Iso.refl A.obj)) ?_)
    (NatIso.ofComponents (fun A => P₁.isoMk (Iso.refl A.obj)) ?_)
  all_goals
    intro A B f
    apply ObjectProperty.hom_ext
    change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
    rw [Category.comp_id, Category.id_comp]

/-- The coefficient pullback is the actual categorical fiber product of the constructed model. -/
private abbrev coefficientPullbackModel {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ) (c : k →+* k') :=
  (Over.pullback (Spec.map (CommRingCat.ofHom c))).obj (minimalScheme P p q n)

/-- The original universal system becomes an actual minimal system over the changed coefficients. -/
private def coefficientPulledUniversal {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    MinimalRealization (P.mapScalars c) p q n (coefficientPullbackModel P p q n c).hom := by
  let B := coefficientPullbackModel P p q n c
  let a := pullback.fst (minimalScheme P p q n).hom (Spec.map (CommRingCat.ofHom c))
  have property := universalMinimalSystem_property P p q n hpositive
  refine ⟨pullbackSystem a (universalMinimalSystem P p q n), property.1.pullback a, ?_,
    IsMinimal.pullback a property.1 property.2.2⟩
  apply (satisfiesLinearLaws_mapScalars_iff P c B.hom _).mpr
  have base : a ≫ (minimalScheme P p q n).hom = B.hom ≫ Spec.map (CommRingCat.ofHom c) :=
    pullback.condition
  exact base ▸ property.2.1.pullback a

/-- Classify the actual pulled universal system on the model over the changed coefficient ring. -/
private def coefficientForward {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    coefficientPullbackModel P p q n c ⟶ minimalScheme (P.mapScalars c) p q n :=
  minimalClassifyingMap (P.mapScalars c) p q n hpositive (coefficientPullbackModel P p q n c)
    (coefficientPulledUniversal P p q n hpositive c)

/-- This classifying map retains the actual coefficient-pulled universal realization. -/
private def coefficientForwardUniversalIso {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    pullbackSystem (pullback.fst (minimalScheme P p q n).hom (Spec.map (CommRingCat.ofHom c)))
      (universalMinimalSystem P p q n) ≅
    pullbackSystem (coefficientForward P p q n hpositive c).left
      (universalMinimalSystem (P.mapScalars c) p q n) :=
  (minimalClassifyingIso (P.mapScalars c) p q n hpositive (coefficientPullbackModel P p q n c)
    (coefficientPulledUniversal P p q n hpositive c)).symm

/-- The universal system of the changed model is an actual minimal system for the original Laws. -/
private def coefficientChangedUniversal {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    MinimalRealization P p q n
      ((minimalScheme (P.mapScalars c) p q n).hom ≫ Spec.map (CommRingCat.ofHom c)) :=
by
  have property := universalMinimalSystem_property (P.mapScalars c) p q n hpositive
  exact ⟨universalMinimalSystem (P.mapScalars c) p q n, property.1,
    (satisfiesLinearLaws_mapScalars_iff P c (minimalScheme (P.mapScalars c) p q n).hom _).mp property.2.1,
    property.2.2⟩

/-- Classify that universal system for the original coefficient model. -/
private def coefficientOriginalClassifying {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    Over.mk ((minimalScheme (P.mapScalars c) p q n).hom ≫ Spec.map (CommRingCat.ofHom c)) ⟶
      minimalScheme P p q n :=
  minimalClassifyingMap P p q n hpositive (Over.mk ((minimalScheme (P.mapScalars c) p q n).hom ≫ Spec.map (CommRingCat.ofHom c)))
    (coefficientChangedUniversal P p q n hpositive c)

/-- The original classifying counit identifies the actual changed universal realization. -/
private def coefficientOriginalClassifyingIso {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    pullbackSystem (coefficientOriginalClassifying P p q n hpositive c).left
      (universalMinimalSystem P p q n) ≅ universalMinimalSystem (P.mapScalars c) p q n :=
  minimalClassifyingIso P p q n hpositive (Over.mk ((minimalScheme (P.mapScalars c) p q n).hom ≫ Spec.map (CommRingCat.ofHom c)))
    (coefficientChangedUniversal P p q n hpositive c)

/-- The original classifying map and changed base map give the inverse map into the actual fiber product. -/
private def coefficientBackward {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    minimalScheme (P.mapScalars c) p q n ⟶ coefficientPullbackModel P p q n c :=
  Over.homMk (pullback.lift (coefficientOriginalClassifying P p q n hpositive c).left
    (minimalScheme (P.mapScalars c) p q n).hom (Over.w _)) (by simp)

/-- Classifying the changed universal system and then the pulled original one gives the identity. -/
private theorem coefficientBackward_forward {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    coefficientBackward P p q n hpositive c ≫ coefficientForward P p q n hpositive c =
      𝟙 (minimalScheme (P.mapScalars c) p q n) := by
  let M' := minimalScheme (P.mapScalars c) p q n
  let f := coefficientForward P p q n hpositive c
  let h := coefficientBackward P p q n hpositive c
  let a := pullback.fst (minimalScheme P p q n).hom (Spec.map (CommRingCat.ofHom c))
  let f₀ := coefficientOriginalClassifying P p q n hpositive c
  have project : h.left ≫ a = f₀.left := by
    dsimp only [h, coefficientBackward, a]
    exact pullback.lift_fst _ _ _
  let compare : pullbackSystem (h ≫ f).left (universalMinimalSystem (P.mapScalars c) p q n) ≅
      universalMinimalSystem (P.mapScalars c) p q n :=
    (LinearSystem.pullbackCompIso f.left h.left (universalMinimalSystem (P.mapScalars c) p q n)).symm ≪≫
      (LinearSystem.pullbackFunctor h.left).mapIso (coefficientForwardUniversalIso P p q n hpositive c).symm ≪≫
      LinearSystem.pullbackCompIso a h.left (universalMinimalSystem P p q n) ≪≫
      eqToIso (congrArg (fun z => pullbackSystem z (universalMinimalSystem P p q n)) project) ≪≫
      coefficientOriginalClassifyingIso P p q n hpositive c
  exact minimalRepresentingMap_eq_of_iso (P.mapScalars c) p q n hpositive M' (h ≫ f) (𝟙 M')
    (compare ≪≫ (LinearSystem.pullbackIdIso M'.left (universalMinimalSystem (P.mapScalars c) p q n)).symm)

/-- The two actual classifying maps are also inverse on the coefficient fiber product. -/
private theorem coefficientForward_backward {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    coefficientForward P p q n hpositive c ≫ coefficientBackward P p q n hpositive c =
      𝟙 (coefficientPullbackModel P p q n c) := by
  let B := coefficientPullbackModel P p q n c
  let f := coefficientForward P p q n hpositive c
  let h := coefficientBackward P p q n hpositive c
  let a := pullback.fst (minimalScheme P p q n).hom (Spec.map (CommRingCat.ofHom c))
  let f₀ := coefficientOriginalClassifying P p q n hpositive c
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (B.hom ≫ Spec.map (CommRingCat.ofHom c))
  let oldMap : T ⟶ minimalScheme P p q n := Over.homMk (f.left ≫ f₀.left) (by
    change (f.left ≫ f₀.left) ≫ (minimalScheme P p q n).hom = B.hom ≫ Spec.map (CommRingCat.ofHom c)
    rw [Category.assoc, Over.w f₀]
    change f.left ≫ ((minimalScheme (P.mapScalars c) p q n).hom ≫ Spec.map (CommRingCat.ofHom c)) = _
    rw [← Category.assoc, Over.w f])
  let oldProjection : T ⟶ minimalScheme P p q n := Over.homMk a pullback.condition
  let compare : pullbackSystem oldMap.left (universalMinimalSystem P p q n) ≅
      pullbackSystem oldProjection.left (universalMinimalSystem P p q n) :=
    (LinearSystem.pullbackCompIso f₀.left f.left (universalMinimalSystem P p q n)).symm ≪≫
      (LinearSystem.pullbackFunctor f.left).mapIso (coefficientOriginalClassifyingIso P p q n hpositive c) ≪≫
      (coefficientForwardUniversalIso P p q n hpositive c).symm
  have oldEqual := minimalRepresentingMap_eq_of_iso P p q n hpositive T oldMap oldProjection compare
  have project : h.left ≫ a = f₀.left := by
    dsimp only [h, coefficientBackward, a]
    exact pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (f.left ≫ h.left) ≫ a = 𝟙 _ ≫ a
    rw [Category.assoc, project, Category.id_comp]
    exact congrArg (fun z : T ⟶ minimalScheme P p q n => z.left) oldEqual
  · change (f.left ≫ h.left) ≫ B.hom = 𝟙 _ ≫ B.hom
    rw [Category.assoc, Over.w h, Over.w f, Category.id_comp]

/-- Theorem 6.12: the constructed minimal-realization scheme commutes with every coefficient-ring change. -/
def minimalSchemeBaseChangeIso {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    (Over.pullback (Spec.map (CommRingCat.ofHom c))).obj (minimalScheme P p q n) ≅
      minimalScheme (P.mapScalars c) p q n where
  hom := coefficientForward P p q n hpositive c
  inv := coefficientBackward P p q n hpositive c
  hom_inv_id := coefficientForward_backward P p q n hpositive c
  inv_hom_id := coefficientBackward_forward P p q n hpositive c

/-- The actual projection from the coefficient-base-changed scheme to its original model. -/
def minimalBaseChangeProjection {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ) (c : k →+* k') :
    ((Over.pullback (Spec.map (CommRingCat.ofHom c))).obj (minimalScheme P p q n)).left ⟶
      (minimalScheme P p q n).left :=
  pullback.fst (minimalScheme P p q n).hom (Spec.map (CommRingCat.ofHom c))

/-- The coefficient-base-change isomorphism identifies the actual universal realizations. -/
def minimalSchemeBaseChangeUniversalIso {k' : Type u} [CommRing k']
    (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (c : k →+* k') :
    pullbackSystem (minimalBaseChangeProjection P p q n c) (universalMinimalSystem P p q n) ≅
      pullbackSystem (minimalSchemeBaseChangeIso P p q n hpositive c).hom.left
        (universalMinimalSystem (P.mapScalars c) p q n) :=
  coefficientForwardUniversalIso P p q n hpositive c

end

end SHIGURE.MinimalScheme
