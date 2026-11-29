import Formal.SHIGURE.Part2.Schemes.AffineFppfRefinement
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! # Smooth scheme morphisms and literal infinitesimal lifting

The scheme-morphism smoothness definition of Chapter 6.4 is compared with
native mathlib smoothness. Faithfully flat algebra descent supplies
locality along every original fppf covering family.

## Implementation notes

Nilpotent thickenings retain their actual kernel ideal sheaves. Affine
lifts and local-ring test schemes connect the literal lifting property
to formal smoothness of stalks. For fppf descent, conormal base change
and projectivity of differentials give native algebra smoothness;
the native morphism-property descent API then treats scheme families.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

noncomputable section

universe u v

/-- A nilpotent closed immersion uses the actual ideal sheaf kernel. -/
def IsNilpotentClosedImmersion {Z₀ Z : Scheme.{u}} (i : Z₀ ⟶ Z) : Prop :=
  IsClosedImmersion i ∧ IsNilpotent i.ker

/-- A nilpotent ideal sheaf has full support. This is the ideal-sheaf
API used to pass from an infinitesimal thickening to its underlying points. -/
private theorem idealSheaf_support_eq_top_of_isNilpotent {Z : Scheme.{u}}
    (I : Z.IdealSheafData) (hI : IsNilpotent I) : I.support = ⊤ := by
  obtain ⟨n, hn⟩ := hI
  cases n with
  | zero =>
      have hsupport : (⊥ : TopologicalSpace.Closeds Z) = ⊤ :=
        congrArg Scheme.IdealSheafData.support hn
      apply top_unique
      rw [← hsupport]
      exact bot_le
  | succ n =>
      have hsupport := congrArg Scheme.IdealSheafData.support hn
      simpa only [Scheme.IdealSheafData.support_pow_succ,
        Scheme.IdealSheafData.support_bot] using hsupport

/-- The actual point map of a nilpotent closed immersion is surjective;
the proof uses its kernel ideal sheaf, rather than assuming a homeomorphism. -/
private theorem nilpotentClosedImmersion_surjective {Z₀ Z : Scheme.{u}}
    (i : Z₀ ⟶ Z) (hi : IsNilpotentClosedImmersion i) : Surjective i := by
  letI : IsClosedImmersion i := hi.1
  have hsupport := idealSheaf_support_eq_top_of_isNilpotent i.ker hi.2
  have hrange : Set.range i = Set.univ := by
    rw [← i.isClosedEmbedding.isClosed_range.closure_eq, ← i.support_ker, hsupport]
    rfl
  exact ⟨Set.range_eq_univ.mp hrange⟩

/-- Evaluation on an affine open preserves nilpotence of the kernel
ideal sheaf. This supplies the ring-theoretic lifting hypothesis. -/
private theorem nilpotentClosedImmersion_ker_appTop {Z₀ Z : Scheme.{u}}
    [IsAffine Z] (i : Z₀ ⟶ Z) (hi : IsNilpotentClosedImmersion i) :
    IsNilpotent (RingHom.ker i.appTop.hom) := by
  letI : IsClosedImmersion i := hi.1
  obtain ⟨n, hn⟩ := hi.2
  refine ⟨n, ?_⟩
  have h := congrArg (fun I : Z.IdealSheafData =>
    I.ideal ⟨⊤, isAffineOpen_top Z⟩) hn
  simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot] using h

/-- Restricting an actual nilpotent closed immersion to an open of its
target preserves the same nilpotence exponent on every affine chart. -/
private theorem nilpotentClosedImmersion_restrict {Z₀ Z : Scheme.{u}}
    (i : Z₀ ⟶ Z) (hi : IsNilpotentClosedImmersion i) (W : Z.Opens) :
    IsNilpotentClosedImmersion (i ∣_ W) := by
  letI : IsClosedImmersion i := hi.1
  refine ⟨inferInstance, ?_⟩
  obtain ⟨n, hn⟩ := hi.2
  refine ⟨n, Scheme.IdealSheafData.ext ?_⟩
  funext V
  change ((i ∣_ W).ker ^ n).ideal V = (⊥ : Ideal _)
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.ker_morphismRestrict_ideal]
  have h := congrArg (fun I : Z.IdealSheafData =>
    I.ideal ⟨W.ι ''ᵁ V, V.2.image_of_isOpenImmersion W.ι⟩) hn
  exact h

/-- On actual affine schemes, native smoothness solves every nilpotent
closed-immersion lifting square. The ring lift is transported through
`isoSpec`, with both commuting triangles retained as scheme equalities. -/
private theorem smooth_affine_nilpotent_lift {X Y Z₀ Z : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine Z]
    (f : X ⟶ Y) [Smooth f] (i : Z₀ ⟶ Z)
    (hi : IsNilpotentClosedImmersion i) (a : Z₀ ⟶ X) (b : Z ⟶ Y)
    (hab : a ≫ f = i ≫ b) :
    ∃ lift : Z ⟶ X, lift ≫ f = b ∧ i ≫ lift = a := by
  letI : IsClosedImmersion i := hi.1
  obtain ⟨hZ₀, hi_surjective⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  letI : IsAffine Z₀ := hZ₀
  letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  letI : Algebra Γ(Y, ⊤) Γ(Z, ⊤) := b.appTop.hom.toAlgebra
  letI : Algebra Γ(Y, ⊤) Γ(Z₀, ⊤) := (a ≫ f).appTop.hom.toAlgebra
  have hs : f.appTop.hom.Smooth :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth) (f := f)).mp inferInstance
  haveI : Algebra.Smooth Γ(Y, ⊤) Γ(X, ⊤) := hs.toAlgebra
  let a' : Γ(X, ⊤) →ₐ[Γ(Y, ⊤)] Γ(Z₀, ⊤) :=
    { a.appTop.hom with commutes' := fun _ => rfl }
  let i' : Γ(Z, ⊤) →ₐ[Γ(Y, ⊤)] Γ(Z₀, ⊤) :=
    { i.appTop.hom with
      commutes' := fun r => by
        change i.appTop.hom (b.appTop.hom r) = (a ≫ f).appTop.hom r
        rw [hab]
        rfl }
  let l := Algebra.FormallySmooth.liftOfSurjective a' i' hi_surjective
    (nilpotentClosedImmersion_ker_appTop i hi)
  let L : Γ(X, ⊤) ⟶ Γ(Z, ⊤) := CommRingCat.ofHom l.toRingHom
  have hLf : f.appTop ≫ L = b.appTop := by
    ext r
    exact l.commutes r
  have hLi : L ≫ i.appTop = a.appTop := by
    ext r
    exact Algebra.FormallySmooth.liftOfSurjective_apply a' i' hi_surjective
      (nilpotentClosedImmersion_ker_appTop i hi) r
  refine ⟨Z.isoSpec.hom ≫ Spec.map L ≫ X.isoSpec.inv, ?_, ?_⟩
  · calc
      (Z.isoSpec.hom ≫ Spec.map L ≫ X.isoSpec.inv) ≫ f =
          Z.isoSpec.hom ≫ Spec.map L ≫ Spec.map f.appTop ≫ Y.isoSpec.inv := by
            rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality f]
      _ = b := by
        rw [← Spec.map_comp_assoc, hLf, Scheme.isoSpec_hom_naturality_assoc]
        simp only [Iso.hom_inv_id, Category.comp_id]
  · calc
      i ≫ (Z.isoSpec.hom ≫ Spec.map L ≫ X.isoSpec.inv) =
          Z₀.isoSpec.hom ≫ Spec.map i.appTop ≫ Spec.map L ≫ X.isoSpec.inv := by
            rw [Scheme.isoSpec_hom_naturality_assoc]
      _ = a := by
        rw [← Spec.map_comp_assoc, hLi, Scheme.isoSpec_hom_naturality_assoc]
        simp only [Iso.hom_inv_id, Category.comp_id]

/-- The local infinitesimal lifting property used to define smoothness
in 6.4. Lifts are required on an open cover of the actual thickening. -/
def HasLocalNilpotentLifting {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ {Z₀ Z : Scheme.{u}} (i : Z₀ ⟶ Z), IsNilpotentClosedImmersion i →
    ∀ (a : Z₀ ⟶ X) (b : Z ⟶ Y), a ≫ f = i ≫ b →
      ∃ cover : Scheme.OpenCover.{u,u} Z, ∀ j, ∃ lift : cover.X j ⟶ X,
        lift ≫ f = cover.f j ≫ b ∧
        pullback.fst i (cover.f j) ≫ a = pullback.snd i (cover.f j) ≫ lift

/-- Affine evaluation detects nilpotence of a closed immersion's kernel. -/
private theorem nilpotentClosedImmersion_of_ker_appTop {Z₀ Z : Scheme.{u}}
    [IsAffine Z] (i : Z₀ ⟶ Z) [IsClosedImmersion i]
    (hi : IsNilpotent (RingHom.ker i.appTop.hom)) : IsNilpotentClosedImmersion i := by
  obtain ⟨n, hn⟩ := hi
  refine ⟨inferInstance, n, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot] using hn

/-- A surjective ring map with nilpotent kernel gives the literal
nilpotent closed immersion of its spectra, including its ideal sheaf. -/
private theorem nilpotentClosedImmersion_SpecMap {A B : CommRingCat.{u}}
    (g : B ⟶ A) (hg : Function.Surjective g)
    (hn : IsNilpotent (RingHom.ker g.hom)) :
    IsNilpotentClosedImmersion (Spec.map g) := by
  letI : IsClosedImmersion (Spec.map g) := IsClosedImmersion.spec_of_surjective g hg
  apply nilpotentClosedImmersion_of_ker_appTop
  have hker : RingHom.ker (Spec.map g).appTop.hom =
      (RingHom.ker g.hom).comap (Scheme.ΓSpecIso B).hom.hom := by
    rw [RingHom.comap_ker]
    have he := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality g)
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at he
    rw [← he]
    exact (RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).1).symm
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  rw [hker]
  let e : Γ(Spec B, ⊤) ≃+* B := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  change ((RingHom.ker g.hom).comap e.toRingHom) ^ n = ⊥
  apply bot_unique
  calc
    ((RingHom.ker g.hom).comap e.toRingHom) ^ n ≤
        ((RingHom.ker g.hom) ^ n).comap e.toRingHom :=
          Ideal.le_comap_pow (f := e.toRingHom) (K := RingHom.ker g.hom) n
    _ = ⊥ := by
      rw [hn]
      exact (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective

/-- For a local-ring test scheme, local nilpotent lifting gives a global
lift: an open immersion whose image contains the closed point is an
isomorphism. This reduces infinitesimal comparisons to local test rings. -/
private theorem localNilpotentLifting_lift_localRing {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : HasLocalNilpotentLifting f)
    (B : CommRingCat.{u}) [IsLocalRing B] {Z₀ : Scheme.{u}}
    (i : Z₀ ⟶ Spec B) (hi : IsNilpotentClosedImmersion i)
    (a : Z₀ ⟶ X) (b : Spec B ⟶ Y) (hab : a ≫ f = i ≫ b) :
    ∃ lift : Spec B ⟶ X, lift ≫ f = b ∧ i ≫ lift = a := by
  obtain ⟨cover, lifts⟩ := hf i hi a b hab
  let j := cover.idx (IsLocalRing.closedPoint B)
  have hpoint : IsLocalRing.closedPoint B ∈ (cover.f j).opensRange :=
    cover.covers (IsLocalRing.closedPoint B)
  have hrange : (cover.f j).opensRange = ⊤ :=
    (IsLocalRing.closedPoint_mem_iff _).mp hpoint
  haveI : Surjective (cover.f j) := ⟨by
    rw [← Set.range_eq_univ]
    exact congrArg SetLike.coe hrange⟩
  haveI : IsIso (cover.f j) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨l, hlf, hli⟩ := lifts j
  refine ⟨inv (cover.f j) ≫ l, ?_, ?_⟩
  · rw [Category.assoc, hlf, IsIso.inv_hom_id_assoc]
  · let s : Z₀ ⟶ pullback i (cover.f j) :=
      pullback.lift (𝟙 Z₀) (i ≫ inv (cover.f j)) (by simp)
    have h := congrArg (s ≫ ·) hli
    simpa only [s, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      Category.id_comp, Category.assoc] using h.symm

/-- Formal smoothness of a local algebra is detected by nilpotent
surjections from local algebras. Localizing a polynomial presentation at
the inverse image of the maximal ideal keeps its source formally smooth. -/
private theorem formallySmooth_of_localSplittings
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]
    (H : ∀ (B : Type u) [CommRing B] [Algebra R B] [IsLocalRing B]
      (g : B →ₐ[R] A), Function.Surjective g → IsNilpotent (RingHom.ker g.toRingHom) →
      ∃ s : A →ₐ[R] B, g.comp s = AlgHom.id R A) : Algebra.FormallySmooth R A := by
  let P := (Algebra.Generators.self R A).toExtension
  let M := (IsLocalRing.maximalIdeal A).primeCompl
  haveI : IsLocalization M A := IsLocalization.self (by
    intro x hx
    exact IsLocalRing.notMem_maximalIdeal.mp hx)
  let Q : Algebra.Extension R A := P.localization M
  let p : Ideal P.Ring := (IsLocalRing.maximalIdeal A).comap (algebraMap P.Ring A)
  haveI : p.IsPrime := Ideal.IsPrime.comap _
  haveI : IsLocalRing Q.Ring := by
    change IsLocalRing (Localization.AtPrime p)
    infer_instance
  haveI : Algebra.FormallySmooth R P.Ring :=
    inferInstanceAs (Algebra.FormallySmooth R (MvPolynomial A R))
  haveI : Algebra.FormallySmooth R Q.Ring := by
    change Algebra.FormallySmooth R (Localization (M.comap (algebraMap P.Ring A)))
    infer_instance
  let π : Q.Ring →ₐ[R] A := IsScalarTower.toAlgHom R Q.Ring A
  let B := Q.Ring ⧸ RingHom.ker π.toRingHom ^ 2
  let κ : B →ₐ[R] A := π.kerSquareLift
  have hκ : Function.Surjective κ :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ Q.algebraMap_surjective
  haveI : Nontrivial B := κ.toRingHom.domain_nontrivial
  haveI : IsLocalRing B := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  have hn : IsNilpotent (RingHom.ker κ.toRingHom) := by
    refine ⟨2, ?_⟩
    change RingHom.ker κ.toRingHom ^ 2 = ⊥
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨s, hs⟩ := H B κ hκ hn
  exact (Algebra.FormallySmooth.iff_split_surjection π Q.algebraMap_surjective).mpr ⟨s, hs⟩

/-- The local-ring points equivalence makes local maps out of one fixed
stalk faithful. This is the extraction API for infinitesimal test lifts. -/
private theorem local_stalkMap_ext {X : Scheme.{u}} (x : X)
    (B : CommRingCat.{u}) [IsLocalRing B] (φ ψ : X.presheaf.stalk x ⟶ B)
    [IsLocalHom φ.hom] [IsLocalHom ψ.hom]
    (h : Spec.map φ ≫ X.fromSpecStalk x = Spec.map ψ ≫ X.fromSpecStalk x) : φ = ψ := by
  have he : (⟨x, ⟨φ, inferInstance⟩⟩ :
      Σ x, {s : X.presheaf.stalk x ⟶ B // IsLocalHom s.hom}) = ⟨x, ⟨ψ, inferInstance⟩⟩ :=
    (SpecToEquivOfLocalRing X B).symm.injective h
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2)

/-- Literal local infinitesimal lifting gives formal smoothness of every
stalk map, by testing nilpotent local algebras and extracting local ring
maps from the resulting scheme lifts. -/
private theorem localNilpotentLifting_formallySmooth_stalkMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : HasLocalNilpotentLifting f) (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  let R := Y.presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  letI : Algebra R A := (f.stalkMap x).hom.toAlgebra
  change Algebra.FormallySmooth R A
  apply formallySmooth_of_localSplittings R A
  intro B _ _ _ g hg hnil
  haveI : IsLocalHom g.toRingHom := IsLocalHom.of_surjective g.toRingHom hg
  haveI : IsLocalHom (g.toRingHom.comp (algebraMap R B)) := by
    change IsLocalHom ((g : B →+* A).comp (algebraMap R B))
    rw [g.comp_algebraMap]
    exact inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  haveI : IsLocalHom (algebraMap R B) :=
    isLocalHom_of_comp (algebraMap R B) g.toRingHom
  let G : CommRingCat.of B ⟶ A := CommRingCat.ofHom g.toRingHom
  let β : R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  have hβ : β ≫ G = f.stalkMap x := by
    ext r
    exact g.commutes r
  have hsquare : X.fromSpecStalk x ≫ f =
      Spec.map G ≫ (Spec.map β ≫ Y.fromSpecStalk (f x)) := by
    rw [← Spec.map_comp_assoc, hβ, Scheme.SpecMap_stalkMap_fromSpecStalk]
  obtain ⟨l, hlf, hli⟩ := localNilpotentLifting_lift_localRing f hf (.of B)
    (Spec.map G) (nilpotentClosedImmersion_SpecMap G hg hnil)
    (X.fromSpecStalk x) (Spec.map β ≫ Y.fromSpecStalk (f x)) hsquare
  have hx : l (IsLocalRing.closedPoint B) = x := by
    rw [← Spec_closedPoint (f := G), ← Scheme.Hom.comp_apply, hli,
      Scheme.fromSpecStalk_closedPoint]
  obtain ⟨σ, hσlocal, hσ⟩ : ∃ σ : A ⟶ CommRingCat.of B,
      IsLocalHom σ.hom ∧ Spec.map σ ≫ X.fromSpecStalk x = l := by
    dsimp only [A]
    subst x
    exact ⟨Scheme.stalkClosedPointTo l, inferInstance,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk l⟩
  letI : IsLocalHom σ.hom := hσlocal
  have hσg : σ ≫ G = 𝟙 A := by
    apply local_stalkMap_ext x A
    rw [Spec.map_comp_assoc, hσ, hli, Spec.map_id, Category.id_comp]
  haveI : IsLocalHom (f.stalkMap x ≫ σ).hom :=
    RingHom.isLocalHom_comp σ.hom (f.stalkMap x).hom
  have hRσ : f.stalkMap x ≫ σ = β := by
    apply local_stalkMap_ext (f x) (.of B)
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hσ, hlf]
  let s : A →ₐ[R] B :=
    { σ.hom with
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hRσ) r }
  refine ⟨s, AlgHom.coe_ringHom_injective ?_⟩
  exact congrArg CommRingCat.Hom.hom hσg

/-- Native smooth morphisms solve nilpotent lifting squares locally on the
actual thickening. Affine lifts are assembled into a point-indexed open
cover; no compatibility of lifts on overlaps is required. -/
private theorem smooth_hasLocalNilpotentLifting {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] : HasLocalNilpotentLifting f := by
  intro Z₀ Z i hi a b hab
  letI : IsClosedImmersion i := hi.1
  have hi_surjective := nilpotentClosedImmersion_surjective i hi
  have hi_open : Topology.IsOpenEmbedding i :=
    i.isClosedEmbedding.isEmbedding.isOpenEmbedding_of_surjective hi_surjective.surj
  have localLift (z : Z) : ∃ (W : Z.Opens), IsAffineOpen W ∧ z ∈ W ∧
      ∃ lift : W.toScheme ⟶ X, lift ≫ f = W.ι ≫ b ∧
        pullback.fst i W.ι ≫ a = pullback.snd i W.ι ≫ lift := by
    obtain ⟨z₀, hz₀⟩ := hi_surjective.surj z
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (b z)) TopologicalSpace.isOpen_univ
    let U : Y.Opens := U
    have hazU : a z₀ ∈ f ⁻¹ᵁ U := by
      change f (a z₀) ∈ U
      rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply, hz₀]
      exact hzU
    obtain ⟨_, ⟨V, hV, rfl⟩, hazV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hazU
        (U.2.preimage f.continuous)
    let V : X.Opens := V
    let imageOpen : Z.Opens :=
      ⟨i '' (a ⁻¹' (V : Set X)), hi_open.isOpenMap _ (V.2.preimage a.continuous)⟩
    have hzImage : z ∈ imageOpen := ⟨z₀, hazV, hz₀⟩
    have hzBoth : z ∈ imageOpen ⊓ b ⁻¹ᵁ U := ⟨hzImage, hzU⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWle⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open hzBoth
        (imageOpen ⊓ b ⁻¹ᵁ U).2
    let W : Z.Opens := W
    have haW : i ⁻¹ᵁ W ≤ a ⁻¹ᵁ V := by
      intro p hp
      obtain ⟨q, hq, hqp⟩ := (hWle hp).1
      exact i.isClosedEmbedding.injective hqp ▸ hq
    letI : IsAffine U.toScheme := hU
    letI : IsAffine V.toScheme := hV
    letI : IsAffine W.toScheme := hW
    let f' := f.resLE U V hVU
    let a' := a.resLE V (i ⁻¹ᵁ W) haW
    let b' := b.resLE U W (fun z hz => (hWle hz).2)
    have hsquare : a' ≫ f' = (i ∣_ W) ≫ b' := by
      apply (cancel_mono U.ι).mp
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι_assoc, morphismRestrict_ι_assoc, a', b', f']
      rw [hab]
    obtain ⟨l, hlf, hli⟩ := smooth_affine_nilpotent_lift f' (i ∣_ W)
      (nilpotentClosedImmersion_restrict i hi W) a' b' hsquare
    refine ⟨W, hW, hzW, l ≫ V.ι, ?_, ?_⟩
    · calc
        (l ≫ V.ι) ≫ f = l ≫ f' ≫ U.ι := by
          rw [Category.assoc, Scheme.Hom.resLE_comp_ι]
        _ = W.ι ≫ b := by rw [← Category.assoc, hlf, Scheme.Hom.resLE_comp_ι]
    · calc
        pullback.fst i W.ι ≫ a =
            (pullbackRestrictIsoRestrict i W).hom ≫ a' ≫ V.ι := by
              rw [Scheme.Hom.resLE_comp_ι, pullbackRestrictIsoRestrict_hom_ι_assoc]
        _ = pullback.snd i W.ι ≫ (l ≫ V.ι) := by
          rw [← hli]
          simp only [Category.assoc, pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]
  choose W hW hzW l hlf hli using localLift
  let cover : Scheme.OpenCover.{u,u} Z := Scheme.Cover.mkOfCovers Z
    (fun z => (W z).toScheme) (fun z => (W z).ι)
    (fun z => ⟨z, ⟨z, hzW z⟩, rfl⟩)
  exact ⟨cover, fun z => ⟨l z, hlf z, hli z⟩⟩

/-- Native smoothness agrees with the literal local infinitesimal lifting
definition in 6.4, through affine lifts and formal smoothness of stalks. -/
theorem smooth_iff_lfp_localNilpotentLifting {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Smooth f ↔ LocallyOfFinitePresentation f ∧ HasLocalNilpotentLifting f := by
  constructor
  · intro hf
    letI : Smooth f := hf
    exact ⟨inferInstance, smooth_hasLocalNilpotentLifting f⟩
  · intro h
    letI : LocallyOfFinitePresentation f := h.1
    apply f.smoothLocus_eq_top_iff.mp
    apply top_unique
    intro x _
    exact localNilpotentLifting_formallySmooth_stalkMap f h.2 x

/-- The standard flatness property of 6.4 is supplied by the native instance. -/
theorem smooth_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : Flat f := inferInstance

/-- Native smoothness is stable under every scheme base change. -/
theorem smooth_baseChange {X Y T : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y) [Smooth f] :
    Smooth (pullback.snd f g) := inferInstance

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The actual scalar-extension map of algebra extensions. The conormal
and cotangent-complex maps below are native extension functoriality. -/
private def extensionBaseChangeHom
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Algebra.Extension R A) (B : Type u) [CommRing B] [Algebra R B] :
    Algebra.Extension.Hom P (P.baseChange (T := B)) where
  toRingHom := algebraMap P.Ring (B ⊗[R] P.Ring)
  toRingHom_algebraMap r := by
    change (1 : B) ⊗ₜ[R] algebraMap R P.Ring r = algebraMap R B r ⊗ₜ[R] (1 : P.Ring)
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  algebraMap_toRingHom r := rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Flat base change of an algebra extension preserves its conormal
module. This is the conormal comparison needed for smoothness descent. -/
private def cotangentBaseChangeEquiv
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Algebra.Extension R A) (B : Type u) [CommRing B] [Algebra R B]
    [Module.Flat R A] :
    (P.baseChange (T := B)).Cotangent ≃ₗ[B ⊗[R] A]
      (B ⊗[R] A) ⊗[A] P.Cotangent := by
  let Q := P.baseChange (T := B)
  let T := B ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P.Ring Q.Ring := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P.Ring T := Algebra.compHom T (algebraMap P.Ring A)
  haveI : IsScalarTower P.Ring A T := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring Q.Ring T := by
    apply IsScalarTower.of_algebraMap_eq'
    ext r
    rfl
  let eker : Q.ker ≃ₗ[Q.Ring] Q.Ring ⊗[P.Ring] P.ker :=
    Algebra.kerTensorProductMapIdToAlgHomEquiv R P.Ring A B P.algebraMap_surjective
  exact Q.cotangentEquiv.symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) eker ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange P.Ring Q.Ring T T P.ker ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange P.Ring A T T P.ker).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) P.cotangentEquiv

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The conormal base-change equivalence identifies the native extension
map with the canonical pure tensor. This is the faithful-flatness bridge. -/
private theorem cotangentBaseChangeEquiv_map
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Algebra.Extension R A) (B : Type u) [CommRing B] [Algebra R B]
    [Module.Flat R A] (x : P.Cotangent) :
    cotangentBaseChangeEquiv P B
      (Algebra.Extension.Cotangent.map (extensionBaseChangeHom P B) x) =
      (1 : B ⊗[R] A) ⊗ₜ[A] x := by
  obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  let Q := P.baseChange (T := B)
  let T := B ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P.Ring Q.Ring := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P.Ring T := Algebra.compHom T (algebraMap P.Ring A)
  haveI : IsScalarTower P.Ring A T := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring Q.Ring T := by
    apply IsScalarTower.of_algebraMap_eq'
    ext r
    rfl
  let z : Q.ker := ⟨(1 : B) ⊗ₜ[R] y.1, by
    change (1 : B) ⊗ₜ[R] algebraMap P.Ring A y.1 = 0
    rw [show algebraMap P.Ring A y.1 = 0 from y.2, TensorProduct.tmul_zero]⟩
  let eker : Q.ker ≃ₗ[Q.Ring] Q.Ring ⊗[P.Ring] P.ker :=
    Algebra.kerTensorProductMapIdToAlgHomEquiv R P.Ring A B P.algebraMap_surjective
  have heker : eker z = (1 : Q.Ring) ⊗ₜ[P.Ring] y := by
    apply eker.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change z = (Algebra.kerTensorProductMapIdToAlgHomEquiv R P.Ring A B
      P.algebraMap_surjective).symm (((1 : B) ⊗ₜ[R] (1 : P.Ring)) ⊗ₜ[P.Ring] y)
    apply Subtype.ext
    rw [Algebra.kerTensorProductMapIdToAlgHomEquiv_symm_apply]
    simp only [one_mul]
    rfl
  have hmap : Algebra.Extension.Cotangent.map (extensionBaseChangeHom P B)
      (Algebra.Extension.Cotangent.mk y) = Algebra.Extension.Cotangent.mk z := rfl
  have hsymm : Q.cotangentEquiv.symm (Algebra.Extension.Cotangent.mk z) =
      (1 : B ⊗[R] A) ⊗ₜ[Q.Ring] z := by
    apply Q.cotangentEquiv.injective
    simp only [LinearEquiv.apply_symm_apply, Algebra.Extension.contangentEquiv_tmul,
      one_smul]
  rw [hmap]
  dsimp only [cotangentBaseChangeEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [hsymm]
  erw [TensorProduct.AlgebraTensorModule.congr_tmul
    (LinearEquiv.refl T T) eker (1 : T) z]
  rw [heker]
  erw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul
    (R := P.Ring) (A := Q.Ring) (B := T) (M := T) (N := P.ker)
    (1 : T) y (1 : Q.Ring)]
  rw [one_smul]
  erw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul
    (R := P.Ring) (A := A) (B := T) (M := T) (N := P.ker) (1 : T) y]
  erw [TensorProduct.AlgebraTensorModule.congr_tmul
    (LinearEquiv.refl T T) P.cotangentEquiv (1 : T) ((1 : A) ⊗ₜ[P.Ring] y)]
  simp only [LinearEquiv.refl_apply, Algebra.Extension.contangentEquiv_tmul, one_smul]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- A faithfully flat scalar extension is injective on conormal modules,
through the actual base-change comparison. -/
private theorem cotangent_map_baseChange_injective
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Algebra.Extension R A) (B : Type u) [CommRing B] [Algebra R B]
    [Module.Flat R A] [Module.FaithfullyFlat R B] :
    Function.Injective (Algebra.Extension.Cotangent.map (extensionBaseChangeHom P B)) := by
  let T := B ⊗[R] A
  haveI : Module.FaithfullyFlat A T := Module.FaithfullyFlat.of_linearEquiv A
    (A ⊗[R] B) (Algebra.TensorProduct.commRight R A B).symm.toLinearEquiv
  intro x y hxy
  have h := congrArg (cotangentBaseChangeEquiv P B) hxy
  rw [cotangentBaseChangeEquiv_map, cotangentBaseChangeEquiv_map] at h
  exact (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := T) P.Cotangent) h

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Smooth algebras descend along faithfully flat scalar extension.
Finite presentation and flatness descend first; conormal injectivity and
projectivity of differentials then give native formal smoothness. -/
private theorem smooth_of_faithfullyFlat_baseChange
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.FaithfullyFlat R B]
    [Algebra.Smooth B (B ⊗[R] A)] : Algebra.Smooth R A := by
  let T := B ⊗[R] A
  haveI : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat B
  haveI : Module.Flat R A := Module.Flat.of_flat_tensorProduct R A B
  haveI : Module.FaithfullyFlat A T := Module.FaithfullyFlat.of_linearEquiv A
    (A ⊗[R] B) (Algebra.TensorProduct.commRight R A B).symm.toLinearEquiv
  haveI : Module.Flat T (T ⊗[A] KaehlerDifferential R A) :=
    Module.Flat.of_linearEquiv (KaehlerDifferential.tensorKaehlerEquiv R B A T)
  haveI : Module.Flat A (KaehlerDifferential R A) :=
    Module.Flat.of_flat_tensorProduct A (KaehlerDifferential R A) T
  haveI : Module.Projective A (KaehlerDifferential R A) :=
    Module.Flat.projective_of_finitePresentation
  let P := Algebra.Generators.self R A
  let Q := P.toExtension.baseChange (T := B)
  haveI : Algebra.FormallySmooth B Q.Ring := by
    change Algebra.FormallySmooth B (B ⊗[R] MvPolynomial A R)
    infer_instance
  obtain ⟨l, hl⟩ := Q.formallySmooth_iff_split_injection.mp
    (inferInstanceAs (Algebra.FormallySmooth B T))
  have hQ : Function.Injective Q.cotangentComplex :=
    (show Function.LeftInverse l Q.cotangentComplex from
      fun x => DFunLike.congr_fun hl x).injective
  have hP : Function.Injective P.toExtension.cotangentComplex := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply (cotangent_map_baseChange_injective P.toExtension B)
    apply hQ
    rw [map_zero, ← Algebra.Extension.CotangentSpace.map_cotangentComplex, hx, map_zero]
    simp only [map_zero]
  haveI : Subsingleton P.toExtension.H1Cotangent :=
    P.toExtension.subsingleton_h1Cotangent.mpr hP
  haveI : Subsingleton (Algebra.H1Cotangent R A) := P.equivH1Cotangent.symm.subsingleton
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Native ring smoothness codescends along faithfully flat maps. This
connects the algebra proof to mathlib's scheme-morphism descent API. -/
private theorem ringSmooth_codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Smooth RingHom.FaithfullyFlat := by
  refine .mk _ RingHom.Smooth.propertyIsLocal.respectsIso
    fun R S T _ _ _ _ _ h h' => ?_
  rw [RingHom.smooth_algebraMap] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  letI : Module.FaithfullyFlat R S := h
  letI : Algebra.Smooth S (S ⊗[R] T) := h'
  exact smooth_of_faithfullyFlat_baseChange R T S

/-- Smoothness of schemes descends along a flat, surjective morphism
locally of finite presentation, by the native ring-property comparison. -/
private theorem smooth_descendsAlong_fppf :
    MorphismProperty.DescendsAlong @Smooth
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  haveI : MorphismProperty.DescendsAlong @Smooth
      ((@Surjective ⊓ @Flat) ⊓ @QuasiCompact) :=
    HasRingHomProperty.descendsAlong
      (P := @Smooth) (Q := RingHom.Smooth) (Q' := RingHom.FaithfullyFlat)
      (P' := @Surjective ⊓ @Flat)
      (fun _ _ f h => ⟨h.2, IsLocalIso.le_of_isZariskiLocalAtSource @Flat _ _ f h.1⟩)
      (fun {_ _ f} h => (flat_and_surjective_SpecMap_iff f).mp ⟨h.2, h.1⟩)
      ringSmooth_codescendsAlong_faithfullyFlat
  infer_instance

/-- Smoothness is local along an arbitrary fppf family as in 6.4.
A point-indexed subcover of the original family permits forming its
disjoint union while retaining an arbitrary original indexing universe. -/
theorem smooth_iff_fppfPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (cover : SchemeDescent.FppfCover.{u,v} Y) :
    Smooth f ↔ ∀ i, Smooth (pullback.snd f (cover.f i)) := by
  constructor
  · intro hf
    letI : Smooth f := hf
    intro i
    infer_instance
  · intro h
    haveI := smooth_descendsAlong_fppf
    let U : Y → Scheme.{u} := fun y => cover.X (cover.idx y)
    let g : ∀ y, U y ⟶ Y := fun y => cover.f (cover.idx y)
    let p : (∐ U) ⟶ Y := Sigma.desc g
    haveI : Surjective p := ⟨fun y => by
      obtain ⟨z, hz⟩ := cover.covers y
      exact ⟨Sigma.ι U y z, by simpa only [p, ← Scheme.Hom.comp_apply,
        Sigma.ι_desc] using hz⟩⟩
    haveI : Flat p := IsZariskiLocalAtSource.sigmaDesc
      (P := @Flat) fun y => (cover.map_prop (cover.idx y)).1
    haveI : LocallyOfFinitePresentation p := IsZariskiLocalAtSource.sigmaDesc
      (P := @LocallyOfFinitePresentation) fun y => (cover.map_prop (cover.idx y)).2
    have hpull : Smooth (pullback.snd f p) := by
      apply IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover U)
      intro y
      change Smooth (pullback.snd (pullback.snd f p) (Sigma.ι U y))
      have sq := (IsPullback.of_hasPullback (pullback.snd f p) (Sigma.ι U y)).paste_horiz
        (IsPullback.of_hasPullback f p)
      have sq' : IsPullback
          (pullback.fst (pullback.snd f p) (Sigma.ι U y) ≫ pullback.fst f p)
          (pullback.snd (pullback.snd f p) (Sigma.ι U y)) f (g y) := by
        simpa only [p, Sigma.ι_desc] using sq
      letI : Smooth (pullback.snd f (g y)) := h (cover.idx y)
      have : Smooth (sq'.isoPullback.hom ≫ pullback.snd f (g y)) := inferInstance
      simpa only [sq'.isoPullback_hom_snd] using this
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      (f := f) (g := p) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hpull

end

end SHIGURE.StackGeometry
