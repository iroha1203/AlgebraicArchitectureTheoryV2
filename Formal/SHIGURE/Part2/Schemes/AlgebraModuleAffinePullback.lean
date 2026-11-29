import Formal.SHIGURE.Part2.Schemes.AlgebraModulePullback
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSections
import Formal.SHIGURE.Part2.Schemes.AffineQuasiCoherentFiber
import Mathlib.Algebra.Category.Ring.Constructions

/-! # Affine invertibility of the actual algebra/module pullback comparison

Implementation notes: both original units on affine sections are scalar
extension maps. The module unit is normalized by `affinePullbackSections_isBaseChange`;
the algebra unit is identified with the actual ring pushout of the affine
scheme square. Their common unit equation fixes the canonical comparison.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe u

/-- Two scalar-extension units determine a bijective comparison when
that comparison preserves their original generators. No inverse or base-change
certificate for the comparison is supplied. -/
private theorem bijective_of_baseChange_units
    {R S M N P : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommGroup P] [Module R P] [Module S P]
    [IsScalarTower R S P]
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (h : N →ₗ[S] P)
    (hf : IsBaseChange S f) (hg : IsBaseChange S g)
    (unit : ∀ m, h (f m) = g m) : Function.Bijective h := by
  let i : P →ₗ[S] N := hg.lift f
  have hi : i.comp h = LinearMap.id := by
    apply hf.algHom_ext
    intro m
    change i (h (f m)) = f m
    rw [unit]
    exact hg.lift_eq f m
  have hj : h.comp i = LinearMap.id := by
    apply hg.algHom_ext
    intro m
    change h (i (g m)) = g m
    rw [show i (g m) = f m from hg.lift_eq f m]
    exact unit m
  let e : N ≃ₗ[S] P := {
    h with
    invFun := i
    left_inv := LinearMap.congr_fun hi
    right_inv := LinearMap.congr_fun hj }
  exact e.bijective

/-- An affine direct image has the same actual module as direct image
of its source structure-sheaf module. The map is identity on every section. -/
private def directImageUnitModuleIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    algebraUnderlyingModule (directImageStructure f) ≅
      (Scheme.Modules.pushforward f).obj (unitModule Y) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ => .refl _) (fun _ _ _ => by simp; rfl))

/-- The original affine algebra of `Spec.map b` is quasi-coherent,
by the actual affine direct-image module theorem applied to the unit module. -/
private theorem affineDirectImage_quasiCoherent {R A : CommRingCat.{u}} (b : R ⟶ A) :
    IsQuasiCoherentSheafAlgebra (directImageStructure (Spec.map b)) := by
  let E := (Scheme.Modules.pushforward (Spec.map b)).obj (unitModule (Spec A))
  have represented : (tilde.functor R).essImage E :=
    affinePushforward_essImage b _ ⟨ModuleCat.of A A, ⟨tildeSelf⟩⟩
  have qc : IsQuasiCoherentModule E := (affineQuasiCoherent_iff_essImage R E).mpr represented
  exact IsQuasiCoherentModule.ofIso (directImageUnitModuleIso (Spec.map b)).symm qc

/-- On a spectrum, quasi-coherent module maps are invertible when their
actual global-section maps are bijective. The actual tilde counits perform
the reconstruction, rather than a newly supplied presentation. -/
private theorem isIso_of_bijective_affineSections {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (g : M ⟶ N)
    (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    (bijective : Function.Bijective (g.val.app (op ⊤)).hom) : IsIso g := by
  haveI : IsIso M.fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R M).mp qcM)
  haveI : IsIso N.fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ((affineQuasiCoherent_iff_essImage R N).mp qcN)
  haveI : IsIso ((tilde.adjunction (R := R)).counit.app M) :=
    inferInstanceAs (IsIso M.fromTildeΓ)
  haveI : IsIso ((tilde.adjunction (R := R)).counit.app N) :=
    inferInstanceAs (IsIso N.fromTildeΓ)
  haveI : IsIso ((moduleSpecΓFunctor (R := R)).map g) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr bijective
  haveI : IsIso ((moduleSpecΓFunctor (R := R) ⋙ tilde.functor R).map g) :=
    inferInstanceAs (IsIso ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map g)))
  exact IsIso.of_isIso_fac_left ((tilde.adjunction (R := R)).counit.naturality g).symm

/-- The underlying map of the postcomposition/pushout adjunction is
computed abstractly before specializing to actual sheaf pushouts. -/
private theorem underPostPushout_homEquiv_right
    {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    {X : A} {Y : B} (b : L.obj X ⟶ Y) [HasPushoutsAlong b]
    (C : Under X) (D : Under Y)
    (m : (Under.post L ⋙ Under.pushout b).obj C ⟶ D) :
    (((Under.postAdjunctionLeft adj).comp (Under.mapPushoutAdj b)).homEquiv C D m).right =
      adj.homEquiv C.right D.right (pushout.inl (L.map C.hom) b ≫ m.right) := by
  simp only [Adjunction.comp_homEquiv, Under.mapPushoutAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Ring-sheaf pushouts exist for the actual structure-map leg. The
under-category wrapper is unfolded only to obtain this existing colimit. -/
private instance pullbackStructure_hasPushoutsAlong {X Y : Scheme.{u}} (f : Y ⟶ X) :
    HasPushoutsAlong (pullbackStructureHom f) := by
  intro W h
  change @HasPushout (Sheaf (Opens.grothendieckTopology (Y : TopCat)) CommRingCat) _ _ _ _ h
    (pullbackStructureHom f)
  infer_instance

/-- The actual algebra adjunction reads the inverse-image map through
its specified pushout leg; this fixes the unit used by the module comparison. -/
private theorem pullbackAlgebraHomEquiv_right {X Y : Scheme.{u}} (f : Y ⟶ X)
    {C : Under X.sheaf} {D : Under Y.sheaf}
    (m : (pullbackAlgebra f).obj C ⟶ D) :
    ((pullbackAlgebraAdjunction f).homEquiv C D m).right =
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv C.right D.right
        (pushout.inl ((TopCat.Sheaf.pullback CommRingCat f.base).map C.hom)
          (pullbackStructureHom f) ≫ m.right) := by
  unfold pullbackAlgebraAdjunction
  simp only [Adjunction.ofNatIsoRight, Adjunction.mkOfHomEquiv_homEquiv]
  change ((((Under.postAdjunctionLeft
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base)).comp
      (Under.mapPushoutAdj (pullbackStructureHom f))).homEquiv C D m).right ≫ 𝟙 _) = _
  rw [Category.comp_id]
  exact underPostPushout_homEquiv_right _ _ _ _ _

/-- The original map on functions associated to the first projection
of an actual scheme pullback square. -/
def squareAlgebraMap {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) :
    directImageStructure h ⟶ (pushforwardAlgebra f).obj (directImageStructure down) :=
  directImageStructureMap (Over.homMk left square.w : Over.mk (down ≫ f) ⟶ Over.mk h) ≫
    (QuasiCoherentAlgebra.directImageStructure_comp f down).inv

/-- The affine scheme pullback constructs the actual algebra pullback
isomorphism by its ring-sheaf pushout, with both original legs retained. -/
def squareAlgebraIso {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) [IsAffineHom h] :
    (pullbackAlgebra f).obj (directImageStructure h) ≅ directImageStructure down := by
  let p := affinePullbackAlgebra_isPushout square
  letI := p.hasPushout
  exact Under.isoMk p.isoPushout.symm p.inr_isoPushout_inv

/-- The affine pushout isomorphism has the original geometric functions
map as its algebra-adjunction normalization. -/
theorem squareAlgebraIso_homEquiv {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) [IsAffineHom h] :
    (pullbackAlgebraAdjunction f).homEquiv _ _ (squareAlgebraIso square).hom =
      squareAlgebraMap square := by
  apply Under.UnderMorphism.ext
  rw [pullbackAlgebraHomEquiv_right]
  let p := affinePullbackAlgebra_isPushout square
  letI := p.hasPushout
  change (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv _ _
    (pushout.inl _ _ ≫ p.isoPushout.inv) = (squareAlgebraMap square).right
  rw [p.inl_isoPushout_inv]
  unfold affinePullbackMate
  exact Equiv.apply_symm_apply _ _

/-- A pushout of the four actual ring maps supplies scalar extension
of the first algebra along the coefficient ring map. -/
private theorem ringPushout_isBaseChange
    (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    (square : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap S B))) :
    IsBaseChange S (IsScalarTower.toAlgHom R A B).toLinearMap := by
  haveI : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp square.flip
  exact Algebra.IsPushout.out

/-- The module map induced by the actual affine algebra pushout,
with the original canonical comparison as its first factor. -/
private def squareModuleMap {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) [IsAffineHom h] :
    (Scheme.Modules.pullback f).obj (algebraUnderlyingModule (directImageStructure h)) ⟶
      algebraUnderlyingModule (directImageStructure down) :=
  pullbackAlgebraUnderlyingMap f (directImageStructure h) ≫
    (algebraUnderlyingFunctor Y).map (squareAlgebraIso square).hom

/-- The module map's mate is exactly the original geometric functions
map, as follows from the original algebra unit and the proved pushout normalization. -/
private theorem squareModuleMap_homEquiv {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) [IsAffineHom h] :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (squareModuleMap square) =
      algebraUnderlyingDirectImageMap f (squareAlgebraMap square) := by
  unfold squareModuleMap
  rw [Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (algebraUnderlyingModule (directImageStructure h)) _
      (pullbackAlgebraUnderlyingMap f (directImageStructure h)) ≫
    (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map (squareAlgebraIso square).hom) = _
  rw [pullbackAlgebraUnderlyingMap_homEquiv, ← algebraUnderlyingDirectImageMap_comp_right]
  have normalized := squareAlgebraIso_homEquiv square
  rw [Adjunction.homEquiv_unit] at normalized
  exact congrArg (algebraUnderlyingDirectImageMap f) normalized

/-- Related affine opens in a scheme pullback have the corresponding
inverse-image containment; this uses the actual square equation. -/
private theorem squareInside {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f)
    {U : X.Opens} {V : Y.Opens} (inside : V ≤ f ⁻¹ᵁ U) :
    down ⁻¹ᵁ V ≤ left ⁻¹ᵁ (h ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, square.w, Scheme.Hom.comp_preimage]
  exact down.preimage_mono inside

/-- Evaluation of the original geometric algebra map is the original
first projection's function map on inverse-image opens. -/
private theorem squareAlgebraMap_app {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) (U : X.Opens) :
    (squareAlgebraMap square).right.val.app (op U) =
      left.appLE (h ⁻¹ᵁ U) (down ⁻¹ᵁ (f ⁻¹ᵁ U)) (squareInside square le_rfl) := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- On actual affine sections the module comparison preserves the
original first-projection unit. Naturality moves the same unit through the
specified open restriction; no replacement of the scalar map is made. -/
private theorem squareModuleMap_section {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) [IsAffineHom h]
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : (algebraUnderlyingModule (directImageStructure h)).val.obj (op U.1)) :
    (squareModuleMap square).val.app (op V.1)
        (affinePullbackSectionsMap f (algebraUnderlyingModule (directImageStructure h)) U V inside x) =
      (left.appLE (h ⁻¹ᵁ U.1) (down ⁻¹ᵁ V.1) (squareInside square inside)).hom
        (show Γ(Z, h ⁻¹ᵁ U.1) from x) := by
  let M := algebraUnderlyingModule (directImageStructure h)
  let N := algebraUnderlyingModule (directImageStructure down)
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  have unit := squareModuleMap_homEquiv square
  rw [Adjunction.homEquiv_unit] at unit
  have hx := congrArg (fun a : M ⟶ (Scheme.Modules.pushforward f).obj N => a.val.app (op U.1) x) unit
  change (squareModuleMap square).val.app (op (f ⁻¹ᵁ U.1)) (η.val.app (op U.1) x) =
    (squareAlgebraMap square).right.val.app (op U.1) x at hx
  rw [affinePullbackSectionsMap_apply]
  calc
    _ = N.val.map (homOfLE inside).op
        ((squareModuleMap square).val.app (op (f ⁻¹ᵁ U.1)) (η.val.app (op U.1) x)) :=
      PresheafOfModules.naturality_apply (squareModuleMap square).val (homOfLE inside).op _
    _ = N.val.map (homOfLE inside).op ((squareAlgebraMap square).right.val.app (op U.1) x) :=
      congrArg (N.val.map (homOfLE inside).op) hx
    _ = _ := by
      change (W.presheaf.map ((Opens.map down.base).map (homOfLE inside)).op).hom
        ((squareAlgebraMap square).right.val.app (op U.1) x) = _
      rw [squareAlgebraMap_app]
      exact congrArg (fun a : Γ(Z, h ⁻¹ᵁ U.1) ⟶ Γ(W, down ⁻¹ᵁ V.1) => a.hom x)
        (left.appLE_map (squareInside square le_rfl) ((Opens.map down.base).map (homOfLE inside)).op)

/-- The actual comparison on two related affine opens is bijective:
its two original units are the module scalar-extension unit and the actual
ring-pushout unit of the geometric pullback square. -/
private theorem squareModuleMap_sections_bijective
    {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {h : Z ⟶ X}
    {left : W ⟶ Z} {down : W ⟶ Y} (square : IsPullback left down h f) [IsAffineHom h]
    (qc : IsQuasiCoherentSheafAlgebra (directImageStructure h))
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Bijective ((squareModuleMap square).val.app (op V.1)).hom := by
  let E := algebraUnderlyingModule (directImageStructure h)
  let R := Γ(X, U.1)
  let S := Γ(Y, V.1)
  let M := Γ(Z, h ⁻¹ᵁ U.1)
  let P := Γ(W, down ⁻¹ᵁ V.1)
  let N := ((Scheme.Modules.pullback f).obj E).val.obj (op V.1)
  let a : R ⟶ M := h.app U.1
  let b : R ⟶ S := f.appLE U.1 V.1 inside
  let i : M ⟶ P := left.appLE (h ⁻¹ᵁ U.1) (down ⁻¹ᵁ V.1) (squareInside square inside)
  let j : S ⟶ P := down.app V.1
  letI : Algebra R M := a.hom.toAlgebra
  letI : Algebra R S := b.hom.toAlgebra
  letI : Algebra S P := j.hom.toAlgebra
  letI : Algebra M P := i.hom.toAlgebra
  letI : Algebra R P := (j.hom.comp b.hom).toAlgebra
  letI : Module R N := Module.compHom N b.hom
  letI : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  letI : IsScalarTower R S P := IsScalarTower.of_algebraMap_eq' (by rfl)
  have ringSquare : IsPushout a b i j :=
    affinePullbackSections_isPushout h square ⟨U.1, U.2⟩ ⟨V.1, V.2⟩ inside
  letI : IsScalarTower R M P := IsScalarTower.of_algebraMap_eq' (by
    change j.hom.comp b.hom = i.hom.comp a.hom
    exact congrArg CommRingCat.Hom.hom ringSquare.w.symm)
  let moduleUnit : M →ₗ[R] N := affinePullbackSectionsMap f E U V inside
  let algebraUnit : M →ₗ[R] P := (IsScalarTower.toAlgHom R M P).toLinearMap
  let comparison : N →ₗ[S] P := ((squareModuleMap square).val.app (op V.1)).hom
  have hModule : IsBaseChange S moduleUnit := affinePullbackSections_isBaseChange f E qc U V inside
  have hAlgebra : IsBaseChange S algebraUnit := ringPushout_isBaseChange R M S P ringSquare
  have preservesUnit (x : M) : comparison (moduleUnit x) = algebraUnit x :=
    squareModuleMap_section square U V inside x
  exact bijective_of_baseChange_units moduleUnit algebraUnit comparison hModule hAlgebra preservesUnit

/-- The canonical comparison is invertible for the actual affine
algebra determined by any pair of ring maps. Both maps retain their original
coefficients and no flatness hypothesis is used. -/
theorem affine_pullbackAlgebraUnderlyingMap_isIso
    {R S A : CommRingCat.{u}} (a : R ⟶ S) (b : R ⟶ A) :
    IsIso (pullbackAlgebraUnderlyingMap (Spec.map a)
      (directImageStructure (Spec.map b))) := by
  let f := Spec.map a
  let h := Spec.map b
  let square : IsPullback (pullback.fst h f) (pullback.snd h f) h f :=
    IsPullback.of_hasPullback h f
  have qc : IsQuasiCoherentSheafAlgebra (directImageStructure h) :=
    affineDirectImage_quasiCoherent b
  have qcSource : IsQuasiCoherentModule
      ((Scheme.Modules.pullback f).obj (algebraUnderlyingModule (directImageStructure h))) :=
    IsQuasiCoherentModule.pullback qc
  have qcTarget : IsQuasiCoherentModule
      (algebraUnderlyingModule (directImageStructure (pullback.snd h f))) :=
    IsQuasiCoherentModule.ofIso ((algebraUnderlyingFunctor (Spec S)).mapIso
      (squareAlgebraIso square)) (qc.pullback f)
  have bijective : Function.Bijective ((squareModuleMap square).val.app (op ⊤)).hom :=
    squareModuleMap_sections_bijective square qc
      ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ (by simp)
  haveI : IsIso (squareModuleMap square) :=
    isIso_of_bijective_affineSections (squareModuleMap square) qcSource qcTarget bijective
  haveI : IsIso (pullbackAlgebraUnderlyingMap f (directImageStructure h) ≫
      (algebraUnderlyingFunctor (Spec S)).map (squareAlgebraIso square).hom) :=
    inferInstanceAs (IsIso (squareModuleMap square))
  exact IsIso.of_isIso_comp_right _ ((algebraUnderlyingFunctor (Spec S)).map
    (squareAlgebraIso square).hom)

/-- The actual canonical algebra/module comparison is invertible for
every quasi-coherent algebra and every scheme morphism. The affine step above
and open-local reflection prove the result without any flatness assumption. -/
theorem pullbackAlgebraUnderlyingMap_isIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    {C : Under X.sheaf} (qc : IsQuasiCoherentSheafAlgebra C) :
    IsIso (pullbackAlgebraUnderlyingMap f C) :=
  pullbackAlgebraUnderlyingMap_isIso_of_affine
    affine_pullbackAlgebraUnderlyingMap_isIso f qc

/-- Actual pullback of a quasi-coherent algebra has the canonically
pulled-back underlying module. Its forward map is the original adjunction mate. -/
def pullbackAlgebraUnderlyingModuleIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) (qc : IsQuasiCoherentSheafAlgebra C) :
    (Scheme.Modules.pullback f).obj (algebraUnderlyingModule C) ≅
      algebraUnderlyingModule ((pullbackAlgebra f).obj C) := by
  haveI := pullbackAlgebraUnderlyingMap_isIso f qc
  exact asIso (pullbackAlgebraUnderlyingMap f C)

/-- The forward underlying-module isomorphism is the original adjunction comparison map, so no new
 carrier comparison is chosen. -/
@[simp] theorem pullbackAlgebraUnderlyingModuleIso_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) (qc : IsQuasiCoherentSheafAlgebra C) :
    (pullbackAlgebraUnderlyingModuleIso f C qc).hom = pullbackAlgebraUnderlyingMap f C := rfl

end SHIGURE.SchemeDescent
