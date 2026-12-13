import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeSheafMaps
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeLocalFreeness
import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullbackSections

/-! # Canonical pullback maps of actual symmetric degree sheaves -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TopologicalSpace
open Scheme.Modules
open scoped TensorProduct

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)

/-- The pullback unit on an open supplies the semilinear generator map along a scheme morphism in
Proposition 7.9(4). -/
private def pullbackGeneratorAt (U : X.Opensᵒᵖ) :
    M.val.obj U →ₛₗ[(f.app U.unop).hom]
      ((pullback f).obj M).val.obj (op (f ⁻¹ᵁ U.unop)) where
  toFun := ((pullbackPushforwardAdjunction f).unit.app M).val.app U
  map_add' := map_add _
  map_smul' := (((pullbackPushforwardAdjunction f).unit.app M).val.app U).hom.map_smul

/-- Extend the semilinear pullback of generators to the intrinsic degree piece before sheafifying in
Proposition 7.9(4). -/
private def pullbackDegreeAt (n : ℕ) (U : X.Opensᵒᵖ) :
    intrinsicDegreePiece (X.presheaf.obj U) (M.val.obj U) n →ₛₗ[(f.app U.unop).hom]
      intrinsicDegreePiece (Y.presheaf.obj (op (f ⁻¹ᵁ U.unop)))
        (((pullback f).obj M).val.obj (op (f ⁻¹ᵁ U.unop))) n :=
  degreePieceSemilinearMap (f.app U.unop).hom (pullbackGeneratorAt f M U) n

/-- Compatibility of the pullback unit with restrictions assembles the local degree maps of
Proposition 7.9(4). -/
private theorem pullbackDegreeAt_naturality (n : ℕ) {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (x : (symmetricDegreePresheaf M n).obj U) :
    pullbackDegreeAt f M n V ((symmetricDegreePresheaf M n).map i x) =
      (symmetricDegreePresheaf ((pullback f).obj M) n).map
        (((Opens.map f.base).map i.unop).op) (pullbackDegreeAt f M n U x) := by
  apply Subtype.ext
  let j := ((Opens.map f.base).map i.unop).op
  have h :
      (SymmetricAlgebraSheaf.semilinearMap (f.app V.unop).hom (pullbackGeneratorAt f M V)).comp
          ((SymmetricAlgebraSheaf.presheaf M).map i).hom =
        ((SymmetricAlgebraSheaf.presheaf ((pullback f).obj M)).map j).hom.comp
          (SymmetricAlgebraSheaf.semilinearMap (f.app U.unop).hom (pullbackGeneratorAt f M U)) := by
    apply SymmetricAlgebraSheaf.ringHom_ext
    · intro r
      change SymmetricAlgebraSheaf.semilinearMap (f.app V.unop).hom (pullbackGeneratorAt f M V)
          ((SymmetricAlgebraSheaf.presheaf M).map i
            (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r)) =
        (SymmetricAlgebraSheaf.presheaf ((pullback f).obj M)).map j
          (SymmetricAlgebraSheaf.semilinearMap (f.app U.unop).hom (pullbackGeneratorAt f M U)
            (algebraMap (X.presheaf.obj U) (SymmetricAlgebra (X.presheaf.obj U) (M.val.obj U)) r))
      rw [SymmetricAlgebraSheaf.presheaf_map_algebraMap,
        SymmetricAlgebraSheaf.semilinearMap_algebraMap,
        SymmetricAlgebraSheaf.semilinearMap_algebraMap,
        SymmetricAlgebraSheaf.presheaf_map_algebraMap]
      exact congrArg (algebraMap _ _) (ConcreteCategory.congr_hom (f.c.naturality i) r)
    · intro m
      change SymmetricAlgebraSheaf.semilinearMap (f.app V.unop).hom (pullbackGeneratorAt f M V)
          ((SymmetricAlgebraSheaf.presheaf M).map i
            (SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) m)) =
        (SymmetricAlgebraSheaf.presheaf ((pullback f).obj M)).map j
          (SymmetricAlgebraSheaf.semilinearMap (f.app U.unop).hom (pullbackGeneratorAt f M U)
            (SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) m))
      rw [SymmetricAlgebraSheaf.presheaf_map_ι]
      change SymmetricAlgebraSheaf.semilinearMap (f.app V.unop).hom (pullbackGeneratorAt f M V)
          (SymmetricAlgebra.ι (X.presheaf.obj V) (M.val.obj V) (M.val.map i m)) = _
      rw [SymmetricAlgebraSheaf.semilinearMap_ι, SymmetricAlgebraSheaf.semilinearMap_ι,
        SymmetricAlgebraSheaf.presheaf_map_ι]
      exact congrArg (SymmetricAlgebra.ι _ _)
        (PresheafOfModules.naturality_apply ((pullbackPushforwardAdjunction f).unit.app M).val i m)
  exact congrArg (fun g => g x.val) h

/-- Original intrinsic sections map to the sheafified degree of the pulled-back module. -/
def symmetricDegreePullbackPresheafMap (n : ℕ) :
    symmetricDegreePresheaf M n ⟶
      ((pushforward f).obj (symmetricDegreeSheaf ((pullback f).obj M) n)).val where
  app U := ModuleCat.ofHom
    (X := (symmetricDegreePresheaf M n).obj U)
    (Y := ((pushforward f).obj (symmetricDegreeSheaf ((pullback f).obj M) n)).val.obj U) {
    toFun x := (symmetricDegreeSheafUnit ((pullback f).obj M) n).app
      (op (f ⁻¹ᵁ U.unop)) (pullbackDegreeAt f M n U x)
    map_add' x y := by rw [map_add, map_add]
    map_smul' r x := by
      change (symmetricDegreeSheafUnit ((pullback f).obj M) n).app
          (op (f ⁻¹ᵁ U.unop)) (pullbackDegreeAt f M n U (r • x)) =
        (f.app U.unop).hom r •
          (symmetricDegreeSheafUnit ((pullback f).obj M) n).app
            (op (f ⁻¹ᵁ U.unop)) (pullbackDegreeAt f M n U x)
      rw [LinearMap.map_smulₛₗ, _root_.map_smul] }
  naturality {U V} i := by
    ext x
    have h := PresheafOfModules.naturality_apply
      (symmetricDegreeSheafUnit ((pullback f).obj M) n)
      (((Opens.map f.base).map i.unop).op) (pullbackDegreeAt f M n U x)
    exact (congrArg ((symmetricDegreeSheafUnit ((pullback f).obj M) n).app
      (op (f ⁻¹ᵁ V.unop))) (pullbackDegreeAt_naturality f M n i x)).trans h

/-- The direct-image degree map is generated by the actual module pullback unit. -/
def symmetricDegreePullbackDirectMap (n : ℕ) :
    symmetricDegreeSheaf M n ⟶
      (pushforward f).obj (symmetricDegreeSheaf ((pullback f).obj M) n) :=
  (symmetricDegreeSheafHomEquiv M n _).symm (symmetricDegreePullbackPresheafMap f M n)

/-- The canonical pullback comparison is the adjoint of the original degree map. -/
def symmetricDegreePullbackMap (n : ℕ) :
    (pullback f).obj (symmetricDegreeSheaf M n) ⟶
      symmetricDegreeSheaf ((pullback f).obj M) n :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (symmetricDegreePullbackDirectMap f M n)

/-- On every original intrinsic section, the comparison uses the actual pullback unit. -/
theorem symmetricDegreePullbackMap_unit (n : ℕ) (U : X.Opensᵒᵖ)
    (x : (symmetricDegreePresheaf M n).obj U) :
    (symmetricDegreePullbackMap f M n).val.app (op (f ⁻¹ᵁ U.unop))
        (((pullbackPushforwardAdjunction f).unit.app (symmetricDegreeSheaf M n)).val.app U
          ((symmetricDegreeSheafUnit M n).app U x)) =
      (symmetricDegreeSheafUnit ((pullback f).obj M) n).app (op (f ⁻¹ᵁ U.unop))
        (pullbackDegreeAt f M n U x) := by
  have h := ((pullbackPushforwardAdjunction f).homEquiv
    (symmetricDegreeSheaf M n) (symmetricDegreeSheaf ((pullback f).obj M) n)).apply_symm_apply
      (symmetricDegreePullbackDirectMap f M n)
  rw [Adjunction.homEquiv_unit] at h
  have hU := congrArg (fun g => g.val.app U ((symmetricDegreeSheafUnit M n).app U x)) h
  have q := (symmetricDegreeSheafHomEquiv M n
    ((pushforward f).obj (symmetricDegreeSheaf ((pullback f).obj M) n))).apply_symm_apply
      (symmetricDegreePullbackPresheafMap f M n)
  exact hU.trans (congrArg (fun g => g.app U x) q)

/-- The canonical comparison takes a product to the product of actual pullback generators. -/
theorem symmetricDegreePullbackMap_pure_unit (n : ℕ) (U : X.Opensᵒᵖ)
    (x : ULift.{u} (Fin n) → M.val.obj U) :
    (symmetricDegreePullbackMap f M n).val.app (op (f ⁻¹ᵁ U.unop))
        (((pullbackPushforwardAdjunction f).unit.app (symmetricDegreeSheaf M n)).val.app U
          (symmetricDegreePure M n U x)) =
      symmetricDegreePure ((pullback f).obj M) n (op (f ⁻¹ᵁ U.unop))
        (fun i => ((pullbackPushforwardAdjunction f).unit.app M).val.app U (x i)) := by
  rw [symmetricDegreePure, symmetricDegreePullbackMap_unit, symmetricDegreePure]
  apply congrArg ((symmetricDegreeSheafUnit ((pullback f).obj M) n).app (op (f ⁻¹ᵁ U.unop)))
  apply Subtype.ext
  change SymmetricAlgebraSheaf.semilinearMap (f.app U.unop).hom (pullbackGeneratorAt f M U)
      (∏ i, SymmetricAlgebra.ι _ _ (x i)) =
    ∏ i, SymmetricAlgebra.ι _ _ (pullbackGeneratorAt f M U (x i))
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => SymmetricAlgebraSheaf.semilinearMap_ι _ _ (x i))

/-- For any module sheaf, restriction acts on each factor of a pure section in the affine pullback
calculation of Proposition 7.9(4). -/
private theorem symmetricDegreePure_restrict {Z : Scheme.{u}} (N : Z.Modules)
    (n : ℕ) {U V : Z.Opensᵒᵖ} (i : U ⟶ V) (x : ULift.{u} (Fin n) → N.val.obj U) :
    (symmetricDegreeSheaf N n).val.map i (symmetricDegreePure N n U x) =
      symmetricDegreePure N n V (fun k => N.val.map i (x k)) := by
  let q : (symmetricDegreePresheaf N n).obj U :=
    ⟨∏ k, SymmetricAlgebra.ι (Z.presheaf.obj U) (N.val.obj U) (x k),
      ⟨SymmetricPower.tprod _ x, symPowerToAlgebra_tprod _ _ n x⟩⟩
  have h := PresheafOfModules.naturality_apply (symmetricDegreeSheafUnit N n) i q
  change (symmetricDegreeSheafUnit N n).app V
      ((symmetricDegreePresheaf N n).map i
        q) =
    (symmetricDegreeSheaf N n).val.map i (symmetricDegreePure N n U x) at h
  rw [← h, symmetricDegreePure]
  apply congrArg ((symmetricDegreeSheafUnit N n).app V)
  apply Subtype.ext
  change (SymmetricAlgebraSheaf.presheaf N).map i
      (∏ k, SymmetricAlgebra.ι (Z.presheaf.obj U) (N.val.obj U) (x k)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun k _ => SymmetricAlgebraSheaf.presheaf_map_ι N i (x k))

/-- On related affine opens, pure sections use the original affine pullback-unit maps. -/
theorem symmetricDegreePullbackMap_affine_pure (n : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : ULift.{u} (Fin n) → M.val.obj (op U.1)) :
    (symmetricDegreePullbackMap f M n).val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf M n) U V inside
          (symmetricDegreePure M n (op U.1) x)) =
      symmetricDegreePure ((pullback f).obj M) n (op V.1)
        (fun i => affinePullbackSectionsMap f M U V inside (x i)) := by
  rw [affinePullbackSectionsMap_apply,
    PresheafOfModules.naturality_apply,
    symmetricDegreePullbackMap_pure_unit f M n (op U.1) x,
    symmetricDegreePure_restrict]
  rfl

/-- On affine opens, projectivity from finite local freeness identifies pure quotient tensors with
pure degree sections in Proposition 7.9(4). -/
private theorem degreeAffineUnit_tprod {Z : Scheme.{u}} (N : Z.Modules)
    (hN : IsFiniteLocallyFreeModule N) (U : Z.affineOpens) (n : ℕ)
    [Module.Projective Γ(Z, U.1) (N.val.obj (op U.1))]
    (x : ULift.{u} (Fin n) → N.val.obj (op U.1)) :
    symmetricDegreeSheaf_affineSectionEquiv N hN U n
        (symPowerDegreeEquiv n (SymmetricPower.tprod Γ(Z, U.1) x)) =
      symmetricDegreePure N n (op U.1) x := by
  rw [symmetricDegreeSheaf_affineSectionEquiv_apply]
  unfold symmetricDegreePure
  apply congrArg ((symmetricDegreeSheafUnit N n).app (op U.1))
  apply Subtype.ext
  exact symPowerDegreeEquiv_tprod n x

/-- Factorization through two linear equivalences transfers bijectivity to the affine pullback
comparison in Proposition 7.9(4). -/
private theorem linearMap_bijective_of_equiv_comparison
    {K : Type*} [Semiring K] {E F G : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [AddCommMonoid G]
    [Module K E] [Module K F] [Module K G]
    (e : E ≃ₗ[K] F) (q : E ≃ₗ[K] G) (a : F →ₗ[K] G)
    (h : a.comp e.toLinearMap = q.toLinearMap) : Function.Bijective a := by
  have he : a = (e.symm.trans q).toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    change a (e x) = q (e.symm (e x))
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun h x
  rw [he]
  exact (e.symm.trans q).bijective

/-- Pointwise agreement on generators identifies the tuples used in the pure tensor comparison of
Proposition 7.9(4). -/
private theorem functionTuple_congr {ι E F : Type*} (a b : E → F)
    (h : ∀ z, a z = b z) (x : ι → E) :
    (fun i => a (x i)) = (fun i => b (x i)) :=
  funext fun i => h (x i)

/-- Given the image of each unit tensor under scalar extension, compute the transported symmetric
product with its scalar in Proposition 7.9(4). -/
private theorem symmetricBaseChange_trans_tprod
    {K B : Type u} [CommRing K] [CommRing B] [Algebra K B]
    {Q L T : Type*} [AddCommGroup Q] [AddCommGroup L] [AddCommGroup T]
    [Module K Q] [Module B L] [Module B T] (n : ℕ)
    (e : B ⊗[K] Q ≃ₗ[B] L) (c : SymmetricDegree B L n ≃ₗ[B] T)
    (k : Q → L) (he : ∀ z, e ((1 : B) ⊗ₜ[K] z) = k z)
    (s : B) (x : ULift.{u} (Fin n) → Q) :
    c (symPowerMap e.toLinearMap (symDegreeBaseChangeEquiv n
      (s ⊗ₜ[K] SymmetricPower.tprod K x))) =
      s • c (SymmetricPower.tprod B (fun i => k (x i))) := by
  rw [symDegreeBaseChangeEquiv_tmul_tprod, _root_.map_smul, symPowerMap_tprod, _root_.map_smul]
  apply congrArg (s • ·)
  apply congrArg c
  apply congrArg (SymmetricPower.tprod B)
  exact functionTuple_congr (fun z => e.toLinearMap ((1 : B) ⊗ₜ[K] z)) k he x


/-- For finite locally free inputs and affine opens related by inverse image containment, scalar
extension proves bijectivity in Proposition 7.9(4). -/
private theorem symmetricDegreePullbackMap_affine_bijective
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Bijective ((symmetricDegreePullbackMap f M n).val.app (op V.1)).hom := by
  let R := Γ(X, U.1)
  let A := Γ(Y, V.1)
  let Q := M.val.obj (op U.1)
  let L := ((pullback f).obj M).val.obj (op V.1)
  let φ := (f.appLE U.1 V.1 inside).hom
  letI : Algebra R A := φ.toAlgebra
  letI : Module.Projective R Q :=
    (SHIGURE.CoefficientDescent.finiteLocallyFree_iff_finite_projective.mp
      (symmetricDegree_affine_coefficients M hM U)).2
  letI : Module.Projective A L :=
    (SHIGURE.CoefficientDescent.finiteLocallyFree_iff_finite_projective.mp
      (symmetricDegree_affine_coefficients ((pullback f).obj M) hM.pullback V)).2
  let b : SymmetricDegree R Q n ≃ₗ[R] (symmetricDegreeSheaf M n).val.obj (op U.1) :=
    (symPowerDegreeEquiv n).trans (symmetricDegreeSheaf_affineSectionEquiv M hM U n)
  let c : SymmetricDegree A L n ≃ₗ[A]
      (symmetricDegreeSheaf ((pullback f).obj M) n).val.obj (op V.1) :=
    (symPowerDegreeEquiv n).trans
      (symmetricDegreeSheaf_affineSectionEquiv ((pullback f).obj M) hM.pullback V n)
  letI : Module R L := Module.compHom _ φ
  letI : IsScalarTower R A L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have generatorBaseChange : IsBaseChange A (affinePullbackSectionsMap f M U V inside) :=
    affinePullbackSections_isBaseChange f M hM.quasiCoherent U V inside
  let e : A ⊗[R] Q ≃ₗ[A] L := generatorBaseChange.equiv
  letI : Module R (((pullback f).obj (symmetricDegreeSheaf M n)).val.obj (op V.1)) :=
    Module.compHom _ φ
  letI : IsScalarTower R A (((pullback f).obj (symmetricDegreeSheaf M n)).val.obj (op V.1)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have degreeBaseChange : IsBaseChange A
      (affinePullbackSectionsMap f (symmetricDegreeSheaf M n) U V inside) :=
    affinePullbackSections_isBaseChange f (symmetricDegreeSheaf M n)
      (symmetricDegreeSheaf_quasiCoherent M hM n) U V inside
  let source : A ⊗[R] SymmetricDegree R Q n ≃ₗ[A]
      ((pullback f).obj (symmetricDegreeSheaf M n)).val.obj (op V.1) :=
    (b.baseChange R A _ _).trans degreeBaseChange.equiv
  let target : A ⊗[R] SymmetricDegree R Q n ≃ₗ[A]
      (symmetricDegreeSheaf ((pullback f).obj M) n).val.obj (op V.1) :=
    (symDegreeBaseChangeEquiv n).trans ((symPowerCongr e).trans c)
  letI : Module R ((symmetricDegreeSheaf ((pullback f).obj M) n).val.obj (op V.1)) :=
    Module.compHom _ φ
  letI : IsScalarTower R A ((symmetricDegreeSheaf ((pullback f).obj M) n).val.obj (op V.1)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hmap : ((symmetricDegreePullbackMap f M n).val.app (op V.1)).hom.comp source.toLinearMap =
      target.toLinearMap := by
    apply symDegreeScalarTensor_ext (R := R) (S := A) (M := Q)
      (N := (symmetricDegreeSheaf ((pullback f).obj M) n).val.obj (op V.1)) n
    intro s x
    change (symmetricDegreePullbackMap f M n).val.app (op V.1)
      (source (s ⊗ₜ[R] SymmetricPower.tprod R x)) = target (s ⊗ₜ[R] SymmetricPower.tprod R x)
    have hs : source (s ⊗ₜ[R] SymmetricPower.tprod R x) =
        s • affinePullbackSectionsMap f (symmetricDegreeSheaf M n) U V inside
          (symmetricDegreePure M n (op U.1) x) := by
      change degreeBaseChange.equiv (s ⊗ₜ[R] b (SymmetricPower.tprod R x)) = _
      rw [IsBaseChange.equiv_tmul]
      apply congrArg (fun z => s • affinePullbackSectionsMap f (symmetricDegreeSheaf M n) U V inside z)
      exact degreeAffineUnit_tprod M hM U n x
    have ht : target (s ⊗ₜ[R] SymmetricPower.tprod R x) =
        s • symmetricDegreePure ((pullback f).obj M) n (op V.1)
          (fun i => affinePullbackSectionsMap f M U V inside (x i)) := by
      change c (symPowerMap e.toLinearMap (symDegreeBaseChangeEquiv n
        (s ⊗ₜ[R] SymmetricPower.tprod R x))) = _
      rw [symmetricBaseChange_trans_tprod n e c
        (fun z => affinePullbackSectionsMap f M U V inside z)
        (fun z => (IsBaseChange.equiv_tmul generatorBaseChange 1 z).trans (one_smul A _)) s x]
      apply congrArg (s • ·)
      exact degreeAffineUnit_tprod ((pullback f).obj M) hM.pullback V n _
    rw [hs, ht, _root_.map_smul, symmetricDegreePullbackMap_affine_pure]
  exact linearMap_bijective_of_equiv_comparison source target _ hmap



/-- For quasi-coherent modules, bijectivity on affine sections detects the local isomorphism
required by Proposition 7.9(4). -/
private theorem degreeAffineRestriction_isIso {Z : Scheme.{u}}
    {P Q : Z.Modules} (a : P ⟶ Q)
    (hP : IsQuasiCoherentModule P) (hQ : IsQuasiCoherentModule Q)
    (V : Z.affineOpens) (bijective : Function.Bijective (a.val.app (op V.1)).hom) :
    IsIso ((restrictFunctor V.property.fromSpec).map a) := by
  let F := restrictFunctor V.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(Z, V.1))
  let T := tilde.functor Γ(Z, V.1)
  let q := F.map a
  letI : IsIso (F.obj P).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hP V)
  letI : IsIso (F.obj Q).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hQ V)
  letI : IsIso ((tilde.adjunction (R := Γ(Z, V.1))).counit.app (F.obj P)) :=
    inferInstanceAs (IsIso (F.obj P).fromTildeΓ)
  letI : IsIso ((tilde.adjunction (R := Γ(Z, V.1))).counit.app (F.obj Q)) :=
    inferInstanceAs (IsIso (F.obj Q).fromTildeΓ)
  letI : IsIso (a.val.app (op V.1)) := (ConcreteCategory.isIso_iff_bijective _).mpr bijective
  have equal : G.map q = (affineModuleSectionsIso V.property P).hom ≫
      a.val.app (op V.1) ≫ (affineModuleSectionsIso V.property Q).inv := by
    apply (cancel_mono (affineModuleSectionsIso V.property Q).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact affineModuleSectionsIso_naturality V.property a
  letI : IsIso (G.map q) := by rw [equal]; infer_instance
  letI : IsIso ((G ⋙ T).map q) := inferInstanceAs (IsIso (T.map (G.map q)))
  exact IsIso.of_isIso_fac_left ((tilde.adjunction (R := Γ(Z, V.1))).counit.naturality q).symm


/-- Actual symmetric degrees commute with arbitrary scheme pullback on finite locally free inputs. -/
theorem symmetricDegreePullbackMap_isIso (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    IsIso (symmetricDegreePullbackMap f M n) := by
  apply moduleMap_isIso_of_affineNeighborhoods
  intro y
  have hy : f y ∈ ⨆ U : X.affineOpens, U.1 := by rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (f ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, hyV, ?_⟩
  exact degreeAffineRestriction_isIso _
    (IsQuasiCoherentModule.pullback (symmetricDegreeSheaf_quasiCoherent M hM n))
    (symmetricDegreeSheaf_quasiCoherent ((pullback f).obj M) hM.pullback n)
    ⟨V, hV⟩ (symmetricDegreePullbackMap_affine_bijective f M hM n U ⟨V, hV⟩ inside)


/-- The isomorphism retains the original canonical adjoint map as its forward arrow. -/
def symmetricDegreePullbackIso (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    (pullback f).obj (symmetricDegreeSheaf M n) ≅ symmetricDegreeSheaf ((pullback f).obj M) n :=
  letI := symmetricDegreePullbackMap_isIso f M hM n
  asIso (symmetricDegreePullbackMap f M n)


/-- Evaluate the adjoint of a module map after the pullback unit to compare sections on inverse
images in Proposition 7.9(4). -/
private theorem modulePullbackAdjoint_apply {E : X.Modules} {T : Y.Modules}
    (a : (pullback f).obj E ⟶ T) (U : X.Opensᵒᵖ) (x : E.val.obj U) :
    (((pullbackPushforwardAdjunction f).homEquiv E T) a).val.app U x =
      a.val.app (op (f ⁻¹ᵁ U.unop))
        (((pullbackPushforwardAdjunction f).unit.app E).val.app U x) := by
  rw [Adjunction.homEquiv_unit]
  rfl


/-- The pullback adjunction recovers the direct-image degree map used to test compatibility with
inclusion in Proposition 7.9(4). -/
private theorem symmetricDegreePullbackMap_adjoint (n : ℕ) :
    ((pullbackPushforwardAdjunction f).homEquiv _ _) (symmetricDegreePullbackMap f M n) =
      symmetricDegreePullbackDirectMap f M n :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _


/-- On pure products the direct-image comparison applies the pullback unit factorwise, giving the
generator test for Proposition 7.9(4). -/
private theorem symmetricDegreePullbackDirectMap_pure (n : ℕ) (U : X.Opensᵒᵖ)
    (x : ULift.{u} (Fin n) → M.val.obj U) :
    (symmetricDegreePullbackDirectMap f M n).val.app U (symmetricDegreePure M n U x) =
      symmetricDegreePure ((pullback f).obj M) n (op (f ⁻¹ᵁ U.unop))
        (fun i => ((pullbackPushforwardAdjunction f).unit.app M).val.app U (x i)) := by
  have h := modulePullbackAdjoint_apply f (symmetricDegreePullbackMap f M n) U
    (symmetricDegreePure M n U x)
  rw [symmetricDegreePullbackMap_adjoint] at h
  exact h.trans (symmetricDegreePullbackMap_pure_unit f M n U x)


/-- The actual Part II algebra pullback adjoint, kept behind its generator API. -/
def symmetricDegreeAlgebraPullbackDirect :
    SymmetricAlgebraSheaf.algebra M ⟶
      (pushforwardAlgebra f).obj (SymmetricAlgebraSheaf.algebra ((pullback f).obj M)) :=
  ((pullbackAlgebraAdjunction f).homEquiv (SymmetricAlgebraSheaf.algebra M)
    (SymmetricAlgebraSheaf.algebra ((pullback f).obj M)))
      ((SymmetricAlgebraSheaf.pullbackIso f).hom.app M)

/-- The protected algebra map retains the actual module pullback generators. -/
theorem symmetricDegreeAlgebraPullbackDirect_ι (U : X.Opensᵒᵖ) (m : M.val.obj U) :
    (symmetricDegreeAlgebraPullbackDirect f M).right.val.app U
        ((SymmetricAlgebraSheaf.ι M).val.app U m) =
      (SymmetricAlgebraSheaf.ι ((pullback f).obj M)).val.app (op (f ⁻¹ᵁ U.unop))
        (((pullbackPushforwardAdjunction f).unit.app M).val.app U m) :=
  SymmetricAlgebraSheaf.pullbackIso_hom_ι f M U m

attribute [irreducible] symmetricDegreeAlgebraPullbackDirect

/-- Transfer a commuting direct-image square across the adjunction to compare the two pullback
composites in Proposition 7.9(4). -/
private theorem adjointSquare {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {E : C} {N T : D} (a : F.obj E ⟶ N) (j : N ⟶ T)
    (d : E ⟶ G.obj N) (b : E ⟶ G.obj T)
    (ha : adj.homEquiv E N a = d) (hs : d ≫ G.map j = b) :
    a ≫ j = (adj.homEquiv E T).symm b := by
  apply (adj.homEquiv E T).injective
  rw [adj.homEquiv_naturality_right, ha, hs, Equiv.apply_symm_apply]

/-- If the degree and algebra maps use the same generator map, pure products give compatibility with
degree inclusion in Proposition 7.9(4). -/
private theorem degreeDirectSquare (N : Y.Modules) (n : ℕ)
    (q : M ⟶ (pushforward f).obj N)
    (a : SymmetricAlgebraSheaf.algebra M ⟶ (pushforwardAlgebra f).obj (SymmetricAlgebraSheaf.algebra N))
    (d : symmetricDegreeSheaf M n ⟶ (pushforward f).obj (symmetricDegreeSheaf N n))
    (hd : ∀ (U : X.Opensᵒᵖ) (x : ULift.{u} (Fin n) → M.val.obj U),
      d.val.app U (symmetricDegreePure M n U x) =
        symmetricDegreePure N n (op (f ⁻¹ᵁ U.unop)) (fun i => q.val.app U (x i)))
    (ha : ∀ (U : X.Opensᵒᵖ) (m : M.val.obj U),
      a.right.val.app U ((SymmetricAlgebraSheaf.ι M).val.app U m) =
        (SymmetricAlgebraSheaf.ι N).val.app (op (f ⁻¹ᵁ U.unop)) (q.val.app U m)) :
    d ≫ (pushforward f).map (symmetricDegreeInclusion N n) =
      symmetricDegreeInclusion M n ≫ algebraUnderlyingDirectImageMap f a := by
  apply symmetricDegreeSheaf_hom_ext_pure M n
  intro U x
  change (symmetricDegreeInclusion N n).val.app (op (f ⁻¹ᵁ U.unop))
      (d.val.app U (symmetricDegreePure M n U x)) =
    (algebraUnderlyingDirectImageMap f a).val.app U
      ((symmetricDegreeInclusion M n).val.app U (symmetricDegreePure M n U x))
  rw [hd, symmetricDegreeInclusion_pure, symmetricDegreeInclusion_pure]
  let ηM := (toSheafify (Opens.grothendieckTopology X)
    (SymmetricAlgebraSheaf.presheaf M)).app U
  let ηN := (toSheafify (Opens.grothendieckTopology Y)
    (SymmetricAlgebraSheaf.presheaf N)).app (op (f ⁻¹ᵁ U.unop))
  change ηN.hom
      (∏ i, SymmetricAlgebra.ι (Y.presheaf.obj (op (f ⁻¹ᵁ U.unop)))
        (N.val.obj (op (f ⁻¹ᵁ U.unop))) (q.val.app U (x i))) =
    (a.right.val.app U).hom (ηM.hom
      (∏ i, SymmetricAlgebra.ι (X.presheaf.obj U) (M.val.obj U) (x i)))
  rw [map_prod, map_prod, map_prod]
  exact Finset.prod_congr rfl (fun i _ => (ha U (x i)).symm)

/-- The degree comparison and the actual Part II symmetric-algebra pullback
have the same underlying module map after the canonical inclusion. -/
theorem symmetricDegreePullbackMap_inclusion (n : ℕ) :
    symmetricDegreePullbackMap f M n ≫ symmetricDegreeInclusion ((pullback f).obj M) n =
      ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
        (symmetricDegreeInclusion M n ≫
          algebraUnderlyingDirectImageMap f (symmetricDegreeAlgebraPullbackDirect f M)) := by
  exact adjointSquare (pullbackPushforwardAdjunction f)
    (symmetricDegreePullbackMap f M n) (symmetricDegreeInclusion ((pullback f).obj M) n)
    (symmetricDegreePullbackDirectMap f M n)
    (symmetricDegreeInclusion M n ≫
      algebraUnderlyingDirectImageMap f (symmetricDegreeAlgebraPullbackDirect f M))
    (symmetricDegreePullbackMap_adjoint f M n)
    (degreeDirectSquare f M ((pullback f).obj M) n
      ((pullbackPushforwardAdjunction f).unit.app M) (symmetricDegreeAlgebraPullbackDirect f M)
      (symmetricDegreePullbackDirectMap f M n)
      (symmetricDegreePullbackDirectMap_pure f M n)
      (symmetricDegreeAlgebraPullbackDirect_ι f M))

/-- The identity pullback constraint cancels the adjunction unit on sections, giving the unit
calculation for Proposition 7.9(4). -/
private theorem degreePullbackId_unit_apply {Z : Scheme.{u}} (T : Z.Modules)
    (U : Z.Opensᵒᵖ) (x : T.val.obj U) :
    ((pullbackId Z).hom.app T).val.app U
      (((pullbackPushforwardAdjunction (𝟙 Z)).unit.app T).val.app U x) = x := by
  have h := pullbackId_homEquiv T
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun g => g.val.app U x) h


/-- The canonical degree pullback comparison respects the actual pullback unit constraint. -/
theorem symmetricDegreePullbackMap_id (M : X.Modules) (n : ℕ) :
    symmetricDegreePullbackMap (𝟙 X) M n ≫
        symmetricDegreeSheafMap ((pullbackId X).hom.app M) n =
      (pullbackId X).hom.app (symmetricDegreeSheaf M n) := by
  apply ((pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, symmetricDegreePullbackMap_adjoint]
  have hid := pullbackId_homEquiv (symmetricDegreeSheaf M n)
  change symmetricDegreePullbackDirectMap (𝟙 X) M n ≫
      (pushforward (𝟙 X)).map (symmetricDegreeSheafMap ((pullbackId X).hom.app M) n) =
    ((pullbackPushforwardAdjunction (𝟙 X)).homEquiv
      (symmetricDegreeSheaf M n) (symmetricDegreeSheaf M n))
      ((pullbackId X).hom.app (symmetricDegreeSheaf M n))
  rw [hid]
  apply symmetricDegreeSheaf_hom_ext_pure M n
  intro U x
  change (symmetricDegreeSheafMap ((pullbackId X).hom.app M) n).val.app U
      ((symmetricDegreePullbackDirectMap (𝟙 X) M n).val.app U
        (symmetricDegreePure M n U x)) = symmetricDegreePure M n U x
  have hp := symmetricDegreePullbackDirectMap_pure (𝟙 X) M n U x
  simp only [Scheme.Hom.id_preimage, op_unop] at hp
  rw [hp, symmetricDegreeSheafMap_pure]
  apply congrArg (symmetricDegreePure M n U)
  funext i
  exact degreePullbackId_unit_apply M U (x i)


/-- Naturality of the pullback unit moves a module morphism through the section calculation for
composition in Proposition 7.9(4). -/
private theorem degreePullbackUnit_naturality {Z W : Scheme.{u}} (g : W ⟶ Z)
    {P Q : Z.Modules} (q : P ⟶ Q) (U : Z.Opensᵒᵖ) (x : P.val.obj U) :
    ((pullback g).map q).val.app (op (g ⁻¹ᵁ U.unop))
      (((pullbackPushforwardAdjunction g).unit.app P).val.app U x) =
      (((pullbackPushforwardAdjunction g).unit.app Q).val.app U (q.val.app U x)) := by
  exact (congrArg (fun a => a.val.app U x) ((pullbackPushforwardAdjunction g).unit.naturality q)).symm


/-- For composable scheme maps, the inverse compositor takes the composite unit to successive units
in Proposition 7.9(4). -/
private theorem degreePullbackComp_inv_unit_apply {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (T : X.Modules) (U : X.Opensᵒᵖ) (x : T.val.obj U) :
    ((pullbackComp g f).inv.app T).val.app (op ((g ≫ f) ⁻¹ᵁ U.unop))
      (((pullbackPushforwardAdjunction (g ≫ f)).unit.app T).val.app U x) =
    (((pullbackPushforwardAdjunction g).unit.app ((pullback f).obj T)).val.app
      (op (f ⁻¹ᵁ U.unop))) (((pullbackPushforwardAdjunction f).unit.app T).val.app U x) := by
  exact congrArg (fun a => a.val.app U x) (pullbackComp_inv_unit f g T)


/-- Composition uses the original module pullback associativity constraint.
No chart, basis or flatness assumption appears in this coherence equation. -/
theorem symmetricDegreePullbackMap_comp {Z : Scheme.{u}} (g : Z ⟶ Y) (n : ℕ) :
    (pullbackComp g f).inv.app (symmetricDegreeSheaf M n) ≫
        (pullback g).map (symmetricDegreePullbackMap f M n) ≫
        symmetricDegreePullbackMap g ((pullback f).obj M) n =
      symmetricDegreePullbackMap (g ≫ f) M n ≫
        symmetricDegreeSheafMap ((pullbackComp g f).inv.app M) n := by
  apply ((pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _).injective
  apply symmetricDegreeSheaf_hom_ext_pure M n
  intro U x
  rw [modulePullbackAdjoint_apply, modulePullbackAdjoint_apply]
  change (symmetricDegreePullbackMap g ((pullback f).obj M) n).val.app
      (op ((g ≫ f) ⁻¹ᵁ U.unop))
      (((pullback g).map (symmetricDegreePullbackMap f M n)).val.app
        (op ((g ≫ f) ⁻¹ᵁ U.unop))
        (((pullbackComp g f).inv.app (symmetricDegreeSheaf M n)).val.app
          (op ((g ≫ f) ⁻¹ᵁ U.unop))
          (((pullbackPushforwardAdjunction (g ≫ f)).unit.app (symmetricDegreeSheaf M n)).val.app U
            (symmetricDegreePure M n U x)))) =
    (symmetricDegreeSheafMap ((pullbackComp g f).inv.app M) n).val.app
      (op ((g ≫ f) ⁻¹ᵁ U.unop))
      ((symmetricDegreePullbackMap (g ≫ f) M n).val.app (op ((g ≫ f) ⁻¹ᵁ U.unop))
        (((pullbackPushforwardAdjunction (g ≫ f)).unit.app (symmetricDegreeSheaf M n)).val.app U
          (symmetricDegreePure M n U x)))
  rw [degreePullbackComp_inv_unit_apply f g (symmetricDegreeSheaf M n) U
      (symmetricDegreePure M n U x)]
  have hn := degreePullbackUnit_naturality g (symmetricDegreePullbackMap f M n)
    (op (f ⁻¹ᵁ U.unop))
    (((pullbackPushforwardAdjunction f).unit.app (symmetricDegreeSheaf M n)).val.app U
      (symmetricDegreePure M n U x))
  simp only [unop_op, ← Scheme.Hom.comp_preimage] at hn
  rw [hn]
  rw [symmetricDegreePullbackMap_pure_unit f M n U x]
  have hg := symmetricDegreePullbackMap_pure_unit g ((pullback f).obj M) n (op (f ⁻¹ᵁ U.unop))
    (fun i => ((pullbackPushforwardAdjunction f).unit.app M).val.app U (x i))
  simp only [unop_op, ← Scheme.Hom.comp_preimage] at hg
  rw [hg]
  rw [symmetricDegreePullbackMap_pure_unit (g ≫ f) M n U x, symmetricDegreeSheafMap_pure]
  apply congrArg (symmetricDegreePure ((pullback g).obj ((pullback f).obj M)) n
    (op ((g ≫ f) ⁻¹ᵁ U.unop)))
  funext i
  exact (degreePullbackComp_inv_unit_apply f g M U (x i)).symm


end SHIGURE.PolynomialRealizations
