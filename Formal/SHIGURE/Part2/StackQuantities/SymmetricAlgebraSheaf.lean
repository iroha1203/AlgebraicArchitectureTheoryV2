import Formal.SHIGURE.Part2.Schemes.AlgebraModuleMaps
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Sites.Sheafification
import Formal.SHIGURE.Part2.Schemes.AffineAlgebraPresentations
import Formal.SHIGURE.Part2.StackQuantities.SymmetricLocalization

/-! # The actual symmetric algebra sheaf

The symmetric algebra in Theorem 6.10 is obtained by sheafifying the
sectionwise symmetric algebra of the given module sheaf.

## Implementation notes

Restriction maps are induced by the semilinear restriction maps of the
module, with their actual changes of coefficient rings. Sheafification
is performed in commutative rings. Thus the result is an algebra under
the scheme's structure sheaf, including for modules with infinitely many
generators. A symmetric algebra of global sections would not define the
required sheaf on a general scheme.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace SymmetricAlgebraSheaf

/-- The ring map induced by a semilinear module map. This is the change
of coefficients API used by the restriction maps of Theorem 6.10. -/
def semilinearMap {R S : Type u} [CommRing R] [CommRing S]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (φ : R →+* S) (f : M →ₛₗ[φ] N) :
    SymmetricAlgebra R M →+* SymmetricAlgebra S N := by
  letI : Algebra R (SymmetricAlgebra S N) :=
    ((algebraMap S (SymmetricAlgebra S N)).comp φ).toAlgebra
  exact (SymmetricAlgebra.lift
    { toFun := fun m => SymmetricAlgebra.ι S N (f m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r m => by
        rw [f.map_smulₛₗ, map_smul]
        change φ r • SymmetricAlgebra.ι S N (f m) =
          ((algebraMap S (SymmetricAlgebra S N)) (φ r)) * _
        exact Algebra.smul_def _ _ }).toRingHom

/-- The change of coefficient map sends a pure generator to the pure
generator of its module image. The rewrite eliminates `semilinearMap`. -/
@[simp] theorem semilinearMap_ι {R S : Type u} [CommRing R] [CommRing S]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (φ : R →+* S) (f : M →ₛₗ[φ] N) (m : M) :
    semilinearMap φ f (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι S N (f m) :=
  by
    letI : Algebra R (SymmetricAlgebra S N) :=
      ((algebraMap S (SymmetricAlgebra S N)).comp φ).toAlgebra
    exact SymmetricAlgebra.lift_ι_apply _ _

/-- The change of coefficient map sends scalar functions through the
given ring map. The rewrite eliminates `semilinearMap`. -/
@[simp] theorem semilinearMap_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (φ : R →+* S) (f : M →ₛₗ[φ] N) (r : R) :
    semilinearMap φ f (algebraMap R (SymmetricAlgebra R M) r) =
      algebraMap S (SymmetricAlgebra S N) (φ r) :=
  by
    letI : Algebra R (SymmetricAlgebra S N) :=
      ((algebraMap S (SymmetricAlgebra S N)).comp φ).toAlgebra
    exact (SymmetricAlgebra.lift _).commutes r

/-- Ring homomorphisms out of a symmetric algebra are determined by
scalars and pure generators. This also applies to semilinear restriction maps. -/
theorem ringHom_ext {R A : Type u} [CommRing R] [CommRing A]
    {M : Type u} [AddCommGroup M] [Module R M]
    {f g : SymmetricAlgebra R M →+* A}
    (scalar : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (generator : ∀ m, f (SymmetricAlgebra.ι R M m) = g (SymmetricAlgebra.ι R M m)) :
    f = g := by
  apply RingHom.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact scalar r
  | ι m => exact generator m
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {X : Scheme.{u}}

/-- The sectionwise symmetric algebra presheaf of the actual module.
Its coefficients on an open are precisely that open's structure functions. -/
def presheaf (E : X.Modules) : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (SymmetricAlgebra (X.presheaf.obj U) (E.val.obj U))
  map {U V} i := CommRingCat.ofHom (semilinearMap (X.presheaf.map i).hom
    { toFun := E.val.map i
      map_add' := map_add _
      map_smul' := E.val.map_smul i })
  map_id U := by
    apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro r
      simp only [CommRingCat.hom_ofHom, semilinearMap_algebraMap]
      exact congrArg (algebraMap _ _) (ConcreteCategory.congr_hom (X.presheaf.map_id U) r)
    · intro m
      simp only [CommRingCat.hom_ofHom, semilinearMap_ι]
      exact congrArg (SymmetricAlgebra.ι _ _) (ConcreteCategory.congr_hom (E.val.map_id U) m)
  map_comp {U V W} i j := by
    apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro r
      simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply,
        semilinearMap_algebraMap]
      exact congrArg (algebraMap _ _) (ConcreteCategory.congr_hom (X.presheaf.map_comp i j) r)
    · intro m
      simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply,
        semilinearMap_ι]
      exact congrArg (SymmetricAlgebra.ι _ _) (ConcreteCategory.congr_hom (E.val.map_comp i j) m)

/-- Actual restriction sends a pure generator to the generator of the
restricted module section. The rewrite removes the presheaf restriction. -/
@[simp] theorem presheaf_map_ι (E : X.Modules) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (m : E.val.obj U) :
    (presheaf E).map i (SymmetricAlgebra.ι _ _ m) =
      SymmetricAlgebra.ι _ _ (E.val.map i m) := semilinearMap_ι _ _ m

/-- Actual restriction transports scalar functions through the structure
presheaf. The rewrite removes the symmetric presheaf restriction. -/
@[simp] theorem presheaf_map_algebraMap (E : X.Modules) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (r : X.presheaf.obj U) :
    (presheaf E).map i (algebraMap (X.presheaf.obj U) (SymmetricAlgebra _ (E.val.obj U)) r) =
      algebraMap (X.presheaf.obj V) (SymmetricAlgebra _ (E.val.obj V)) (X.presheaf.map i r) :=
  semilinearMap_algebraMap _ _ r

/-- The base functions act on the sectionwise symmetric algebra. -/
def presheafAlgebra (E : X.Modules) : X.presheaf ⟶ presheaf E where
  app U := CommRingCat.ofHom (algebraMap _ _)
  naturality U V i := by
    ext r
    exact (semilinearMap_algebraMap _ _ r).symm

/-- The actual commutative algebra sheaf of a module in Theorem 6.10.
No quasi-coherence or finiteness hypothesis is needed for this construction. -/
def algebra (E : X.Modules) : Under X.sheaf :=
  Under.mk (Y := (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat).obj (presheaf E))
    (show X.sheaf ⟶ _ from
      ⟨presheafAlgebra E ≫ toSheafify (Opens.grothendieckTopology X) (presheaf E)⟩)

/-- A module map to the underlying module of an algebra extends on each
open by the symmetric algebra universal property. -/
private def liftAt (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) (U : X.Opensᵒᵖ) :
    (presheaf E).obj U ⟶ C.right.val.obj U := by
  letI : Algebra (X.presheaf.obj U) (C.right.val.obj U) := (C.hom.val.app U).hom.toAlgebra
  exact CommRingCat.ofHom (SymmetricAlgebra.lift
    (show E.val.obj U →ₗ[X.presheaf.obj U] C.right.val.obj U from (f.val.app U).hom)).toRingHom

/-- The local extension sends each generator to its specified module image. -/
@[simp] private theorem liftAt_ι (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    liftAt E C f U (SymmetricAlgebra.ι _ _ m) = f.val.app U m := by
  letI : Algebra (X.presheaf.obj U) (C.right.val.obj U) := (C.hom.val.app U).hom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply _ _

/-- The local extension preserves the given structure morphism. -/
@[simp] private theorem liftAt_algebraMap (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) (U : X.Opensᵒᵖ) (r : X.presheaf.obj U) :
    liftAt E C f U (algebraMap (X.presheaf.obj U) (SymmetricAlgebra _ (E.val.obj U)) r) = C.hom.val.app U r := by
  letI : Algebra (X.presheaf.obj U) (C.right.val.obj U) := (C.hom.val.app U).hom.toAlgebra
  exact (SymmetricAlgebra.lift _).commutes r

/-- The local symmetric algebra extensions commute with actual restriction
maps, hence form a morphism of commutative ring presheaves. -/
def liftPresheaf (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) : presheaf E ⟶ C.right.val where
  app := liftAt E C f
  naturality U V i := by
    apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro r
      change liftAt E C f V (semilinearMap _ _ (algebraMap _ _ r)) =
        C.right.val.map i (liftAt E C f U (algebraMap (X.presheaf.obj U) (SymmetricAlgebra _ (E.val.obj U)) r))
      rw [semilinearMap_algebraMap, liftAt_algebraMap, liftAt_algebraMap]
      exact ConcreteCategory.congr_hom (C.hom.val.naturality i) r
    · intro m
      change liftAt E C f V (semilinearMap _ _ (SymmetricAlgebra.ι _ _ m)) =
        C.right.val.map i (liftAt E C f U (SymmetricAlgebra.ι _ _ m))
      rw [semilinearMap_ι, liftAt_ι, liftAt_ι]
      exact PresheafOfModules.naturality_apply f.val i m

/-- The universal extension on presheaves preserves scalars. -/
theorem presheafAlgebra_liftPresheaf (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) :
    presheafAlgebra E ≫ liftPresheaf E C f = C.hom.val := by
  ext U r
  exact liftAt_algebraMap E C f (op U) r

/-- The extension of a module map to the actual symmetric algebra sheaf.
This uses the sheafification adjunction, not a chosen affine presentation. -/
def lift (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) : algebra E ⟶ C where
  left := 𝟙 _
  right := (sheafificationAdjunction (Opens.grothendieckTopology X) CommRingCat).homEquiv
    (presheaf E) C.right |>.symm (liftPresheaf E C f)
  w := by
    apply Sheaf.hom_ext
    apply Eq.symm
    dsimp only [Functor.const_obj_obj, Category.id_comp]
    change (presheafAlgebra E ≫ toSheafify (Opens.grothendieckTopology X) (presheaf E)) ≫
      sheafifyLift _ (liftPresheaf E C f) C.right.cond = C.hom.val
    rw [Category.assoc, toSheafify_sheafifyLift, presheafAlgebra_liftPresheaf]

/-- Restriction of an algebra-sheaf map to pure module generators.
This is the inverse part of the symmetric algebra universal property. -/
def toModule {E : X.Modules} {C : Under X.sheaf} (g : algebra E ⟶ C) :
    E ⟶ algebraUnderlyingModule C where
  val :=
    { app := fun U => ModuleCat.ofHom
        (X := E.val.obj U) (Y := (algebraUnderlyingModule C).val.obj U)
        { toFun := fun m => g.right.val.app U
            ((toSheafify (Opens.grothendieckTopology X) (presheaf E)).app U
              (SymmetricAlgebra.ι _ _ m))
          map_add' := fun x y => by simp only [map_add]
          map_smul' := fun r m => by
            let η := (toSheafify (Opens.grothendieckTopology X) (presheaf E)).app U
            let a := g.right.val.app U
            let r' : X.presheaf.obj U := r
            change a (η (SymmetricAlgebra.ι _ _ (r' • m))) =
              (show C.right.val.obj U from C.hom.val.app U r') * a (η (SymmetricAlgebra.ι _ _ m))
            rw [map_smul, Algebra.smul_def, map_mul, map_mul]
            congr 1
            have square : (algebra E).hom ≫ g.right = C.hom := Under.w g
            exact ConcreteCategory.congr_hom
              (congrArg (fun k : X.sheaf ⟶ C.right => k.val.app U) square) r' }
      naturality := by
        intro U V i
        ext m
        let η := toSheafify (Opens.grothendieckTopology X) (presheaf E)
        change g.right.val.app V (η.app V (SymmetricAlgebra.ι _ _ (E.val.map i m))) =
          C.right.val.map i (g.right.val.app U (η.app U (SymmetricAlgebra.ι _ _ m)))
        have natural := ConcreteCategory.congr_hom ((η ≫ g.right.val).naturality i)
          (SymmetricAlgebra.ι _ _ m)
        change g.right.val.app V (η.app V ((presheaf E).map i
            (SymmetricAlgebra.ι _ _ m))) = _ at natural
        rw [show (presheaf E).map i (SymmetricAlgebra.ι _ _ m) =
          SymmetricAlgebra.ι _ _ (E.val.map i m) from semilinearMap_ι _ _ m] at natural
        exact natural }

/-- Extending a module map and restricting to the pure generators recovers
that map. This is the generator calculation of Theorem 6.10. -/
theorem toModule_lift (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) : toModule (lift E C f) = f := by
  apply SheafOfModules.hom_ext
  ext U m
  change ((toSheafify (Opens.grothendieckTopology X) (presheaf E)).app U ≫
    (sheafifyLift _ (liftPresheaf E C f) C.right.cond).app U) (SymmetricAlgebra.ι _ _ m) = _
  rw [← NatTrans.comp_app, toSheafify_sheafifyLift]
  exact liftAt_ι E C f U m

/-- A morphism of actual algebra sheaves is recovered from its action on
pure generators. This proves uniqueness in the sheaf universal property. -/
theorem lift_toModule {E : X.Modules} {C : Under X.sheaf} (g : algebra E ⟶ C) :
    lift E C (toModule g) = g := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ C.right.cond
  change toSheafify _ (presheaf E) ≫ sheafifyLift _ (liftPresheaf E C (toModule g)) C.right.cond =
    toSheafify _ (presheaf E) ≫ g.right.val
  rw [toSheafify_sheafifyLift]
  apply NatTrans.ext
  funext U
  apply CommRingCat.hom_ext
  apply ringHom_ext
  · intro r
    change liftAt E C (toModule g) U (algebraMap (X.presheaf.obj U)
      (SymmetricAlgebra _ (E.val.obj U)) r) = _
    rw [liftAt_algebraMap]
    have square : (algebra E).hom ≫ g.right = C.hom := Under.w g
    exact (ConcreteCategory.congr_hom
      (congrArg (fun k : X.sheaf ⟶ C.right => k.val.app U) square) r).symm
  · intro m
    change liftAt E C (toModule g) U (SymmetricAlgebra.ι _ _ m) = _
    rw [liftAt_ι]
    rfl

/-- The symmetric algebra sheaf is free on the actual module sheaf.
Theorem 6.10 uses this equivalence to transport quantities and their laws. -/
def homEquiv (E : X.Modules) (C : Under X.sheaf) :
    (algebra E ⟶ C) ≃ (E ⟶ algebraUnderlyingModule C) where
  toFun := toModule
  invFun := lift E C
  left_inv := lift_toModule
  right_inv := toModule_lift E C

/-- The universal inclusion sends a section of the module to its pure
symmetric algebra generator followed by the sheafification map. -/
def ι (E : X.Modules) : E ⟶ algebraUnderlyingModule (algebra E) :=
  toModule (𝟙 (algebra E))

/-- On every open, the universal inclusion is the actual pure generator
followed by the sheafification map. The rewrite eliminates `ι`. -/
@[simp] theorem ι_apply (E : X.Modules) (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    (ι E).val.app U m =
      (toSheafify (Opens.grothendieckTopology X) (presheaf E)).app U
        (SymmetricAlgebra.ι _ _ m) := rfl

/-- The universal extension on pure generators is the specified module
map. The rewrite eliminates the lift evaluated on the sheafified generator. -/
@[simp] theorem lift_ι_apply (E : X.Modules) (C : Under X.sheaf)
    (f : E ⟶ algebraUnderlyingModule C) (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    (lift E C f).right.val.app U
      ((toSheafify (Opens.grothendieckTopology X) (presheaf E)).app U
        (SymmetricAlgebra.ι _ _ m)) = f.val.app U m :=
  congrArg (fun k : E ⟶ algebraUnderlyingModule C => k.val.app U m) (toModule_lift E C f)

/-- Maps of symmetric algebra sheaves are determined on actual pure
module generators, on every open. This is the public uniqueness API. -/
theorem hom_ext {E : X.Modules} {C : Under X.sheaf} {f g : algebra E ⟶ C}
    (h : ∀ (U : X.Opensᵒᵖ) (m : E.val.obj U),
      f.right.val.app U ((ι E).val.app U m) = g.right.val.app U ((ι E).val.app U m)) : f = g := by
  apply (homEquiv E C).injective
  apply SheafOfModules.hom_ext
  ext U m
  exact h U m

/-- A morphism of actual module sheaves induces a morphism of their
symmetric algebra sheaves, by the universal property. -/
def map {E N : X.Modules} (f : E ⟶ N) : algebra E ⟶ algebra N :=
  lift E (algebra N) (f ≫ ι N)

/-- The induced algebra map sends a pure generator to the generator of
its image under the module map. The rewrite eliminates `map` on generators. -/
@[simp] theorem map_ι_apply {E N : X.Modules} (f : E ⟶ N)
    (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    (map f).right.val.app U ((ι E).val.app U m) = (ι N).val.app U (f.val.app U m) :=
  lift_ι_apply E (algebra N) (f ≫ ι N) U m

/-- Symmetric algebra sheaves preserve identity module maps. -/
theorem map_id (E : X.Modules) : map (𝟙 E) = 𝟙 (algebra E) := by
  apply hom_ext
  intro U m
  exact map_ι_apply (𝟙 E) U m

/-- Symmetric algebra sheaves preserve composition of actual module maps. -/
theorem map_comp {E N P : X.Modules} (f : E ⟶ N) (g : N ⟶ P) :
    map (f ≫ g) = map f ≫ map g := by
  apply hom_ext
  intro U m
  change (map (f ≫ g)).right.val.app U ((ι E).val.app U m) =
    (map g).right.val.app U ((map f).right.val.app U ((ι E).val.app U m))
  rw [map_ι_apply, map_ι_apply, map_ι_apply]
  rfl

/-- The symmetric algebra construction is functorial on actual module
sheaves, as required for structure comparison maps in Definition 6.9. -/
def functor (X : Scheme.{u}) : X.Modules ⥤ Under X.sheaf where
  obj := algebra
  map := map
  map_id := map_id
  map_comp := map_comp

/-- Symmetric algebra is left adjoint to forgetting multiplication on
actual algebra sheaves. Both naturality identities are checked on generators. -/
def adjunction (X : Scheme.{u}) : functor X ⊣ algebraUnderlyingFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := by
        intro E' E C f g
        apply hom_ext
        intro U m
        change (lift E' C (f ≫ g)).right.val.app U ((ι E').val.app U m) =
          (lift E C g).right.val.app U ((map f).right.val.app U ((ι E').val.app U m))
        rw [map_ι_apply]
        exact (lift_ι_apply E' C (f ≫ g) U m).trans (lift_ι_apply E C g U (f.val.app U m)).symm
      homEquiv_naturality_right := by
        intro E C D f g
        apply SheafOfModules.hom_ext
        ext U m
        rfl }

/-- Symmetric algebras commute with arbitrary scheme pullback. This
natural isomorphism compares the actual algebra-sheaf pullback with the
symmetric algebra of the actual pulled-back module; no flatness is used. -/
def pullbackIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    functor X ⋙ pullbackAlgebra f ≅ Scheme.Modules.pullback f ⋙ functor Y :=
  (((adjunction X).comp (pullbackAlgebraAdjunction f)).ofNatIsoRight
    (underlyingDirectImageNatIso f)).leftAdjointUniq
      ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (adjunction Y))

/-- Pullback comparison is natural in every actual module-sheaf map.
This is the structure-comparison naturality required in Theorem 6.10. -/
theorem pullbackIso_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E N : X.Modules} (g : E ⟶ N) :
    (pullbackAlgebra f).map (map g) ≫ (pullbackIso f).hom.app N =
      (pullbackIso f).hom.app E ≫ map ((Scheme.Modules.pullback f).map g) :=
  (pullbackIso f).hom.naturality g

/-- On pure generators, the adjoint of the pullback comparison is the
actual module-pullback unit followed by the new universal generator.
This identifies the isomorphism from uniqueness of adjoints with the
canonical symmetric-algebra comparison in Theorem 6.10. -/
theorem pullbackIso_hom_ι {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules)
    (U : X.Opensᵒᵖ) (m : E.val.obj U) :
    ((pullbackAlgebraAdjunction f).homEquiv (algebra E)
      (algebra ((Scheme.Modules.pullback f).obj E)) ((pullbackIso f).hom.app E)).right.val.app U
        ((ι E).val.app U m) =
      (ι ((Scheme.Modules.pullback f).obj E)).val.app (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).val.app U m) := by
  let a := ((adjunction X).comp (pullbackAlgebraAdjunction f)).ofNatIsoRight
    (underlyingDirectImageNatIso f)
  let b := (Scheme.Modules.pullbackPushforwardAdjunction f).comp (adjunction Y)
  have equal := Adjunction.homEquiv_leftAdjointUniq_hom_app a b E
  exact congrArg (fun k : E ⟶ (Scheme.Modules.pushforward f).obj
      (algebraUnderlyingModule (algebra ((Scheme.Modules.pullback f).obj E))) =>
        k.val.app U m) equal

/-- Sheafification does not change an affine section if the restriction
of the presheaf to the small affine site is already a sheaf.
This is the dense-subsite comparison used for the symmetric algebra. -/
private theorem affine_toSheafify_isIso (P : X.Opensᵒᵖ ⥤ CommRingCat.{u})
    (h : Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      ((Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ P)) (U : X.affineOpens) :
    IsIso ((toSheafify (Opens.grothendieckTopology X) P).app (op U.1)) := by
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  let J := Scheme.AffineZariskiSite.grothendieckTopology X
  let K := Opens.grothendieckTopology X
  let e := G.pushforwardContinuousSheafificationCompatibility CommRingCat J K
  haveI : IsIso (toSheafify J (G.op ⋙ P)) := by
    change IsIso (isoSheafify J h).hom
    infer_instance
  haveI : IsIso ((e.hom.app P).val) := by
    change IsIso ((sheafToPresheaf J CommRingCat).map (e.hom.app P))
    infer_instance
  have equal : toSheafify J (G.op ⋙ P) ≫ (e.hom.app P).val =
      Functor.whiskerLeft G.op (toSheafify K P) :=
    G.toSheafify_pullbackSheafificationCompatibility CommRingCat J K P
  haveI : IsIso (Functor.whiskerLeft G.op (toSheafify K P)) := by
    rw [← equal]
    infer_instance
  exact NatIso.isIso_app_of_isIso (Functor.whiskerLeft G.op (toSheafify K P)) (op ⟨U.1, U.2⟩)

/-- On an affine open, the actual symmetric-algebra restriction is
localization at the specified scalar. The module localization hypothesis
is supplied by the given quasi-coherent module. -/
private theorem symmetricRestriction_localizes (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.AffineZariskiSite) (r : Γ(X, U.1)) :
    let i : op U.1 ⟶ op (X.basicOpen r) := (homOfLE (X.basicOpen_le r)).op
    letI : Algebra (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1)))
      (SymmetricAlgebra Γ(X, X.basicOpen r) (E.val.obj (op (X.basicOpen r)))) :=
        ((presheaf E).map i).hom.toAlgebra
    IsLocalization.Away (algebraMap Γ(X, U.1)
      (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) r)
        (SymmetricAlgebra Γ(X, X.basicOpen r) (E.val.obj (op (X.basicOpen r)))) := by
  let V := X.basicOpen r
  let i : op U.1 ⟶ op V := (homOfLE (X.basicOpen_le r)).op
  let R := Γ(X, U.1)
  let A := Γ(X, V)
  let M := E.val.obj (op U.1)
  let N := E.val.obj (op V)
  let φ : R →+* A := (X.presheaf.map i).hom
  letI : Algebra R A := φ.toAlgebra
  letI : Module R N := Module.compHom N φ
  letI : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : M →ₗ[R] N := (E.val.map i).hom
  haveI : IsLocalization.Away r A := U.2.isLocalization_basicOpen r
  haveI : IsLocalizedModule (.powers r) f := affineSections_localize U.2 E (qc ⟨U.1, U.2⟩) r
  have equal : (symmetricLocalizedModuleMap A M f).toRingHom = ((presheaf E).map i).hom := by
    apply ringHom_ext
    · intro a
      change symmetricLocalizedModuleMap A M f (algebraMap R (SymmetricAlgebra R M) a) =
        (presheaf E).map i (algebraMap R (SymmetricAlgebra R M) a)
      exact ((symmetricLocalizedModuleMap A M f).commutes a).trans
        (presheaf_map_algebraMap E i a).symm
    · intro m
      change symmetricLocalizedModuleMap A M f (SymmetricAlgebra.ι R M m) =
        (presheaf E).map i (SymmetricAlgebra.ι R M m)
      exact (symmetricLocalizedModuleMap_ι A M f m).trans (presheaf_map_ι E i m).symm
  letI : Algebra (SymmetricAlgebra R M) (SymmetricAlgebra A N) := ((presheaf E).map i).hom.toAlgebra
  have localizes := isLocalization_symmetricAlgebra_of_isLocalizedModule A M (.powers r) f
  dsimp only [symmetricLocalizedModuleAlgebra] at localizes
  rw [equal] at localizes
  change IsLocalization ((Submonoid.powers r).map (algebraMap R (SymmetricAlgebra R M))) _ at localizes
  rw [Submonoid.map_powers] at localizes
  exact localizes

/-- The symmetric algebra of a quasi-coherent module, as actual affine
section algebras with their proved localization maps. All modules may have
arbitrarily many generators. -/
def quasiCoherentAlgebra (E : X.Modules) (qc : IsQuasiCoherentModule E) : QuasiCoherentAlgebra X where
  sections := (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ presheaf E
  algebra := Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op (presheafAlgebra E)
  localization U r := symmetricRestriction_localizes E qc U r

/-- For a quasi-coherent module, sheafification is an isomorphism on
every affine open, with no finite generation hypothesis. -/
theorem toSheafify_affine_isIso (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) :
    IsIso ((toSheafify (Opens.grothendieckTopology X) (presheaf E)).app (op U.1)) :=
  affine_toSheafify_isIso (presheaf E) (quasiCoherentAlgebra E qc).affineSectionsSheaf.cond U

/-- The actual affine comparison of Theorem 6.10: symmetric algebra of
module sections equals the sections of the symmetric algebra sheaf.
Its forward map is the sheafification map, so its generator formula is canonical. -/
def affineSectionIso (E : X.Modules) (qc : IsQuasiCoherentModule E) (U : X.affineOpens) :
    letI : Algebra Γ(X, U.1) ((algebra E).right.val.obj (op U.1)) :=
      ((algebra E).hom.val.app (op U.1)).hom.toAlgebra
    SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1)) ≃ₐ[Γ(X, U.1)]
      (algebra E).right.val.obj (op U.1) := by
  letI : Algebra Γ(X, U.1) ((algebra E).right.val.obj (op U.1)) :=
    ((algebra E).hom.val.app (op U.1)).hom.toAlgebra
  let η := (toSheafify (Opens.grothendieckTopology X) (presheaf E)).app (op U.1)
  haveI : IsIso η := toSheafify_affine_isIso E qc U
  exact { (asIso η).commRingCatIsoToRingEquiv with commutes' := fun _ => rfl }

/-- The affine comparison takes a pure generator to the actual universal
module section. The rewrite removes `affineSectionIso` on generators. -/
@[simp] theorem affineSectionIso_ι (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) (m : E.val.obj (op U.1)) :
    affineSectionIso E qc U (SymmetricAlgebra.ι _ _ m) = (ι E).val.app (op U.1) m := rfl

/-- On the dense affine subsite, the sheafification unit is an isomorphism
of algebras under the actual restricted structure sheaf. -/
private def affineAlgebraUnitIso (E : X.Modules) (qc : IsQuasiCoherentModule E) :
    (quasiCoherentAlgebra E qc).affineAlgebraSheaf ≅
      (Under.post (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := CommRingCat.{u})).inverse).obj
        (algebra E) := by
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  let J := Scheme.AffineZariskiSite.grothendieckTopology X
  let K := Opens.grothendieckTopology X
  let η : (quasiCoherentAlgebra E qc).affineSectionsSheaf ⟶
      (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := CommRingCat.{u})).inverse.obj
        (algebra E).right := ⟨Functor.whiskerLeft G.op (toSheafify K (presheaf E))⟩
  haveI : ∀ U, IsIso (η.val.app U) := fun U => toSheafify_affine_isIso E qc ⟨U.unop.1, U.unop.2⟩
  haveI : IsIso η.val := NatIso.isIso_of_isIso_app _
  haveI : IsIso ((sheafToPresheaf J CommRingCat).map η) := by
    change IsIso η.val
    infer_instance
  haveI : IsIso η := isIso_of_reflects_iso η (sheafToPresheaf J CommRingCat)
  exact Under.isoMk (asIso η) (by apply Sheaf.hom_ext; rfl)

/-- Reconstructing the affine localization presentation gives the actual
symmetric algebra sheaf. This is the comparison used to retain the original
module generators when constructing the relative spectrum. -/
def algebraSheafIso (E : X.Modules) (qc : IsQuasiCoherentModule E) :
    (quasiCoherentAlgebra E qc).algebraSheaf ≅ algebra E := by
  let R := Under.post (X := X.sheaf)
    (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := CommRingCat.{u})).inverse
  exact R.preimageIso ((quasiCoherentAlgebra E qc).affineAlgebraSheafIso ≪≫ affineAlgebraUnitIso E qc)

/-- The affine chart square of a localization algebra identifies its
algebra sheaf pullback with the direct image from the chart spectrum.
The proof is kept abstract in the algebra to avoid expanding its gluing data. -/
private def localizationAlgebra_affinePresentation (Q : QuasiCoherentAlgebra X)
    (U : X.affineOpens) :
    (pullbackAlgebra U.2.fromSpec).obj Q.algebraSheaf ≅ directImageStructure
      (Spec.map (Q.algebra.app (op ⟨U.1, U.2⟩))) := by
  let W : X.AffineZariskiSite := ⟨U.1, U.2⟩
  let a := Q.algebra.app (op W)
  have square : CategoryTheory.IsPullback (Q.chart W) (Spec.map a) Q.projection U.2.fromSpec := by
    refine ((Q.isPullback_chart W).flip).of_iso (Iso.refl _) (Iso.refl _)
      U.2.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · change (Spec.map a ≫ U.2.isoSpec.inv) ≫ U.2.isoSpec.hom = 𝟙 _ ≫ Spec.map a
      simp
    · simp
    · change U.1.ι ≫ 𝟙 X = U.2.isoSpec.hom ≫ U.2.fromSpec
      rw [IsAffineOpen.fromSpec, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  let p := affinePullbackAlgebra_isPushout square
  letI := p.hasPushout
  exact Under.isoMk p.isoPushout.symm p.inr_isoPushout_inv

/-- On any affine open, the symmetric algebra sheaf is the actual algebra
associated to the symmetric algebra of the module sections. This retains
the algebra structure, before forgetting multiplication. -/
def affinePresentation (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) :
    (pullbackAlgebra U.2.fromSpec).obj (algebra E) ≅ directImageStructure
      (Spec.map ((quasiCoherentAlgebra E qc).algebra.app (op ⟨U.1, U.2⟩))) :=
  (pullbackAlgebra U.2.fromSpec).mapIso (algebraSheafIso E qc).symm ≪≫
    localizationAlgebra_affinePresentation (quasiCoherentAlgebra E qc) U

/-- The actual symmetric algebra sheaf of a quasi-coherent module is
quasi-coherent. The proof uses the constructed affine algebra presentations,
so quasi-coherence is a theorem rather than an input certificate. -/
theorem isQuasiCoherent_algebra (E : X.Modules) (qc : IsQuasiCoherentModule E) :
    IsQuasiCoherentSheafAlgebra (algebra E) := by
  apply (isQuasiCoherentSheafAlgebra_iff_eachAlgebraPresentation (algebra E)).2
  intro U
  exact ⟨(quasiCoherentAlgebra E qc).sections.obj (op ⟨U.1, U.2⟩),
    (quasiCoherentAlgebra E qc).algebra.app (op ⟨U.1, U.2⟩), ⟨affinePresentation E qc U⟩⟩

end SymmetricAlgebraSheaf

end

end SHIGURE.SchemeDescent
