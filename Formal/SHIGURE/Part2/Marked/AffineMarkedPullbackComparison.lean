import Formal.SHIGURE.Part2.Marked.AffineMarkedComparison
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections

/-! # Actual geometric pullback of finite free markings

The canonical free-sheaf comparison is normalized on actual adjunction
units. This identifies pullback of named markings with scalar extension
and connects their actual kernels to split exactness.
-/

universe u

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open scoped TensorProduct

noncomputable section

variable {X Y : Scheme.{u}}

/-- The affine section pull commutes with every original module-sheaf morphism. -/
theorem affinePullbackSectionsMap_naturality (f : Y ⟶ X) {M N : X.Modules} (q : M ⟶ N)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : M.val.obj (op U.1)) :
    ((Scheme.Modules.pullback f).map q).val.app (op V.1) (affinePullbackSectionsMap f M U V inside x) =
      affinePullbackSectionsMap f N U V inside (q.val.app (op U.1) x) := by
  have h := congrArg (fun m => m.val.app (op U.1) x)
    ((pullbackPushforwardAdjunction f).unit.naturality q)
  have n := congrArg (fun m => m
    (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U.1) x))
    (((Scheme.Modules.pullback f).map q).val.naturality (homOfLE inside).op)
  change _ = _ at h
  change _ = _ at n
  exact n.trans (congrArg (((Scheme.Modules.pullback f).obj N).presheaf.map (homOfLE inside).op) h.symm)

/-- A scheme inverse-image functor has the whole open as a terminal comparison object. -/
private instance opensMapFinal (f : Y ⟶ X) :
    (TopologicalSpace.Opens.map f.base).Final := ⟨fun U => by
  let T : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
    StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : X.Opens) from by simp))
  exact isConnected_of_isTerminal (StructuredArrow U (TopologicalSpace.Opens.map f.base)) (x := T)
    { lift := fun A => StructuredArrow.homMk (homOfLE le_top)
      uniq := fun A m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩

/-- The free pullback comparison retains the actual named generators. -/
theorem freeModuleSheafPullbackIso_ιFree (f : Y ⟶ X) (m : ℕ)
    (a : ULift.{u} (Fin m)) :
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) a) ≫
      (freeModuleSheafPullbackIso f m).hom =
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
        SheafOfModules.ιFree (R := Y.ringCatSheaf) a :=
  SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom a

/-- The unit-sheaf pullback comparison evaluates to the actual section-ring map. -/
private theorem unitPullbackSections (f : Y ⟶ X)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (r : Γ(X, U.1)) :
    (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom).val.app (op V.1)
      (affinePullbackSectionsMap f (SheafOfModules.unit X.ringCatSheaf) U V inside r) =
        (f.appLE U.1 V.1 inside) r := by
  have unit := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_apply] at unit
  have h := congrArg (fun q => q.val.app (op U.1) r) unit
  have natural := congrArg (fun q => q
    (((pullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit X.ringCatSheaf)).val.app
      (op U.1) r))
    ((SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom).val.naturality
      (homOfLE inside).op)
  change _ = _ at h
  change _ = _ at natural
  change _ = Y.presheaf.map (homOfLE inside).op ((f.app U.1) r)
  exact natural.trans (congrArg (fun z => Y.presheaf.map (homOfLE inside).op z) h)

/-- Pulling an original free generator sends its coefficient through the
actual map of section rings and retains its generator name. -/
theorem freeModuleSheafPullbackSections_ιFree (f : Y ⟶ X) (m : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (a : Fin m) (r : Γ(X, U.1)) :
    (freeModuleSheafPullbackIso f m).hom.val.app (op V.1)
      (affinePullbackSectionsMap f
        (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) U V inside
        ((SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m))).val.app
          (op U.1) r)) =
      (SheafOfModules.ιFree (R := Y.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m))).val.app
        (op V.1) ((f.appLE U.1 V.1 inside) r) := by
  rw [← affinePullbackSectionsMap_naturality]
  change ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf)
    (⟨a⟩ : ULift.{u} (Fin m))) ≫ (freeModuleSheafPullbackIso f m).hom).val.app (op V.1) _ = _
  rw [freeModuleSheafPullbackIso_ιFree]
  exact congrArg
    ((SheafOfModules.ιFree (R := Y.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m))).val.app (op V.1))
    (unitPullbackSections f U V inside r)

/-- The actual free-source comparison sends an arbitrary coefficient vector
through the original section-ring map, coordinate by coordinate. -/
theorem freeModuleSheafPullbackSections_coordinates (f : Y ⟶ X) (m : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : Fin m → Γ(X, U.1)) :
    freeModuleSheafSectionsEquiv Y V.1 m
      ((freeModuleSheafPullbackIso f m).hom.val.app (op V.1)
        (affinePullbackSectionsMap f
          (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) U V inside
          ((freeModuleSheafSectionsEquiv X U.1 m).symm x))) =
      fun a => (f.appLE U.1 V.1 inside) (x a) := by
  classical
  have hx : (freeModuleSheafSectionsEquiv X U.1 m).symm x =
      ∑ a : Fin m, (SheafOfModules.ιFree (R := X.ringCatSheaf)
        (⟨a⟩ : ULift.{u} (Fin m))).val.app (op U.1) (x a) := by
    apply (freeModuleSheafSectionsEquiv X U.1 m).injective
    rw [LinearEquiv.apply_symm_apply, map_sum]
    simp_rw [freeModuleSheafSectionsEquiv_ιFree]
    exact (Finset.univ_sum_single x).symm
  rw [hx, map_sum, map_sum, map_sum]
  simp_rw [freeModuleSheafPullbackSections_ιFree, freeModuleSheafSectionsEquiv_ιFree]
  exact Finset.univ_sum_single _

/-- The inverse free-source comparison turns the coordinatewise coefficient
image into the original section pull. This normal form is used by markings. -/
theorem freeModuleSheafPullbackSections_unit (f : Y ⟶ X) (m : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : Fin m → Γ(X, U.1)) :
    (freeModuleSheafPullbackIso f m).inv.val.app (op V.1)
      ((freeModuleSheafSectionsEquiv Y V.1 m).symm
        (fun a => (f.appLE U.1 V.1 inside) (x a))) =
      affinePullbackSectionsMap f
        (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) U V inside
        ((freeModuleSheafSectionsEquiv X U.1 m).symm x) := by
  have h := freeModuleSheafPullbackSections_coordinates f m U V inside x
  have h' := (freeModuleSheafSectionsEquiv Y V.1 m).symm_apply_eq.mpr h.symm
  rw [h']
  exact congrArg (fun q => q.val.app (op V.1)
    (affinePullbackSectionsMap f
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) U V inside
      ((freeModuleSheafSectionsEquiv X U.1 m).symm x)))
    (freeModuleSheafPullbackIso f m).hom_inv_id

end
end SHIGURE.SchemeDescent

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct

noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable {X Y : Scheme.{u}} {b : X ⟶ Spec (CommRingCat.of k)}

/-- Evaluation of the actual geometric marking pullback agrees with
pulling the original marked section, in the same named free coordinates. -/
theorem schemeMarkedPullback_marking_unit (f : Y ⟶ X)
    (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (s : sig.SortType) (x : Fin (generators s) → Γ(X, U.1)) :
    (((schemeMarkedPullback P generators rank f b).obj A).obj.marking s).val.app (op V.1)
      ((SchemeDescent.freeModuleSheafSectionsEquiv Y V.1 (generators s)).symm
        (fun a => (f.appLE U.1 V.1 inside) (x a))) =
      affinePullbackSectionsMap f (A.obj.realization.obj.carrier s) U V inside
        ((A.obj.marking s).val.app (op U.1)
          ((SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s)).symm x)) := by
  change ((Scheme.Modules.pullback f).map (A.obj.marking s)).val.app (op V.1)
    ((SchemeDescent.freeModuleSheafPullbackIso f (generators s)).inv.val.app (op V.1)
      ((SchemeDescent.freeModuleSheafSectionsEquiv Y V.1 (generators s)).symm
        (fun a => (f.appLE U.1 V.1 inside) (x a)))) = _
  rw [freeModuleSheafPullbackSections_unit]
  exact affinePullbackSectionsMap_naturality f (A.obj.marking s) U V inside _

/-- Actual affine readings of geometric pullback are isomorphic to
coefficient extension as structures, retaining every primitive operation. -/
def schemeMarkedPullbackSectionsIso (f : Y ⟶ X)
    (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    TensorRealization.extendStructure Γ(X, U.1) Γ(Y, V.1)
        (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
      (schemeMarkedAffineSections P generators rank
        ((schemeMarkedPullback P generators rank f b).obj A) V).val.realization.obj :=
  schemeStructurePullbackSectionsIso f
    ((schemeRealizationToQuasiCoherent P rank b).obj A.obj.realization) U V inside

/-- The structure comparison is normalized on the actual pullback of each
marked section. This fixes the geometric meaning of its carrier maps. -/
theorem schemeMarkedPullbackSectionsIso_marking_unit (f : Y ⟶ X)
    (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (s : sig.SortType) (x : Fin (generators s) → Γ(X, U.1)) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    (schemeMarkedPullbackSectionsIso P generators rank f A U V inside).hom.onSort s
      ((1 : Γ(Y, V.1)) ⊗ₜ[Γ(X, U.1)]
        ((schemeMarkedAffineSections P generators rank A U).val.marking s x)) =
      (schemeMarkedAffineSections P generators rank
        ((schemeMarkedPullback P generators rank f b).obj A) V).val.marking s
          (fun a => (f.appLE U.1 V.1 inside) (x a)) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  change affinePullbackSectionsEquiv f (A.obj.realization.obj.carrier s)
    (A.obj.realization.property.1 s).1.quasiCoherent U V inside
    ((1 : Γ(Y, V.1)) ⊗ₜ[Γ(X, U.1)]
      ((A.obj.marking s).val.app (op U.1)
        ((SchemeDescent.freeModuleSheafSectionsEquiv X U.1 (generators s)).symm x))) = _
  rw [affinePullbackSectionsEquiv_unit]
  exact (schemeMarkedPullback_marking_unit P generators rank f A U V inside s x).symm

/-- An extension-linear map is determined by the original unit tensors. -/
private theorem tensorMap_ext_unit {R S M N : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (g h : S ⊗[R] M →ₗ[S] N)
    (unit : ∀ x, g ((1 : S) ⊗ₜ[R] x) = h ((1 : S) ⊗ₜ[R] x)) : g = h := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r x =>
    have hr : r ⊗ₜ[R] x = r • ((1 : S) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, unit]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The entire linear marking square commutes with the canonical finite
free scalar-extension equivalence, for arbitrary coefficient changes. -/
theorem schemeMarkedPullbackSectionsIso_marking (f : Y ⟶ X)
    (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (s : sig.SortType) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    ((schemeMarkedPullbackSectionsIso P generators rank f A U V inside).hom.onSort s).comp
      (((schemeMarkedAffineSections P generators rank A U).val.marking s).baseChange Γ(Y, V.1)) =
      ((schemeMarkedAffineSections P generators rank
        ((schemeMarkedPullback P generators rank f b).obj A) V).val.marking s).comp
          (TensorProduct.piScalarRight Γ(X, U.1) Γ(Y, V.1) Γ(Y, V.1)
            (Fin (generators s))).toLinearMap := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  apply tensorMap_ext_unit
  intro x
  have unit := schemeMarkedPullbackSectionsIso_marking_unit P generators rank f A U V inside s x
  simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_one] using unit

/-- Under actual geometric pullback, the extended original marking kernel
injects into the named free source and is exactly the pulled marking kernel.
Finite projectivity supplies split exactness, so no flatness is required. -/
theorem schemeMarkedPullback_kernel_baseChange (f : Y ⟶ X)
    (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (s : sig.SortType) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    let original := schemeMarkedAffineSections P generators rank A U
    let geometric := schemeMarkedAffineSections P generators rank
      ((schemeMarkedPullback P generators rank f b).obj A) V
    let source := TensorProduct.piScalarRight Γ(X, U.1) Γ(Y, V.1) Γ(Y, V.1)
      (Fin (generators s))
    let kernelMap := source.toLinearMap.comp
      ((affineMarkingKernel P generators rank original s).subtype.baseChange Γ(Y, V.1))
    Function.Injective kernelMap ∧
      LinearMap.range kernelMap = affineMarkingKernel P generators rank geometric s := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  let original := schemeMarkedAffineSections P generators rank A U
  let geometric := schemeMarkedAffineSections P generators rank
    ((schemeMarkedPullback P generators rank f b).obj A) V
  let source := TensorProduct.piScalarRight Γ(X, U.1) Γ(Y, V.1) Γ(Y, V.1)
    (Fin (generators s))
  let K := affineMarkingKernel P generators rank original s
  let j := K.subtype.baseChange Γ(Y, V.1)
  let marking := (original.val.marking s).baseChange Γ(Y, V.1)
  let carrier :=
    (schemeMarkedPullbackSectionsIso P generators rank f A U V inside).hom.onSort s
  have square : carrier.comp marking = (geometric.val.marking s).comp source.toLinearMap :=
    schemeMarkedPullbackSectionsIso_marking P generators rank f A U V inside s
  have carrier_inj : Function.Injective carrier := by
    intro x y h
    have left := congrArg
      ((schemeMarkedPullbackSectionsIso P generators rank f A U V inside).inv.onSort s) h
    have hid := congrFun (congrArg TensorStructure.Hom.onSort
      (schemeMarkedPullbackSectionsIso P generators rank f A U V inside).hom_inv_id) s
    have hx := LinearMap.congr_fun hid x
    have hy := LinearMap.congr_fun hid y
    exact hx.symm.trans (left.trans hy)
  obtain ⟨injective, exactness⟩ := affineMarking_kernel_baseChange P generators rank original s
    (S := Γ(Y, V.1))
  refine ⟨source.injective.comp injective, ?_⟩
  change LinearMap.range (source.toLinearMap.comp j) = affineMarkingKernel P generators rank geometric s
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change geometric.val.marking s (source (j z)) = 0
    have mem : j z ∈ LinearMap.range j := ⟨z, rfl⟩
    rw [exactness] at mem
    have commutes := LinearMap.congr_fun square (j z)
    change carrier (marking (j z)) = geometric.val.marking s (source (j z)) at commutes
    rw [show marking (j z) = 0 from mem, map_zero] at commutes
    exact commutes.symm
  · intro x hx
    change geometric.val.marking s x = 0 at hx
    have killed : marking (source.symm x) = 0 := by
      apply carrier_inj
      have commutes := LinearMap.congr_fun square (source.symm x)
      change carrier (marking (source.symm x)) =
        geometric.val.marking s (source (source.symm x)) at commutes
      rw [source.apply_symm_apply, hx] at commutes
      exact commutes.trans (map_zero carrier).symm
    have mem : source.symm x ∈ LinearMap.range j := by
      rw [exactness]
      exact killed
    obtain ⟨z, hz⟩ := mem
    refine ⟨z, ?_⟩
    change source (j z) = x
    rw [hz, source.apply_symm_apply]

end
end SHIGURE.RealizationFamilies.Marked
