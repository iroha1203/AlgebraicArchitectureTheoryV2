import Formal.SHIGURE.Part2.Marked.AffineMarkedPullbackComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedSchemeComparison

/-! # Original-ring coefficients of actual geometric marking pullback

Associated-sheaf full faithfulness compares the original-ring coefficient
carriers before and after actual geometric pullback. Unit normalization
identifies their marking maps and hence their actual kernels for arbitrary
coefficient changes.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct ChangeOfRings

noncomputable section

/-- Recover the coefficient comparison from actual associated sheaves.
The diagram uses the original carrier identifications on both spectra. -/
@[irreducible] private def coefficientPullbackCarrierIso {R S : CommRingCat.{u}} (a : R ⟶ S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {E : (Spec R).Modules}
    (eR : tilde M ≅ E)
    (eS : tilde N ≅ (Scheme.Modules.pullback (Spec.map a)).obj E) :
    (ModuleCat.extendScalars a.hom).obj M ≅ N :=
  (tilde.fullyFaithfulFunctor (R := S)).preimageIso
    (((tildePullbackIso a).app M).symm ≪≫
      (Scheme.Modules.pullback (Spec.map a)).mapIso eR ≪≫ eS.symm)

/-- The recovered coefficient isomorphism retains its defining actual
sheaf diagram after applying the original target carrier comparison. -/
private theorem coefficientPullbackCarrierIso_diagram {R S : CommRingCat.{u}} (a : R ⟶ S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {E : (Spec R).Modules}
    (eR : tilde M ≅ E)
    (eS : tilde N ≅ (Scheme.Modules.pullback (Spec.map a)).obj E) :
    tilde.map (coefficientPullbackCarrierIso a eR eS).hom ≫ eS.hom =
      ((tildePullbackIso a).app M).inv ≫
        (Scheme.Modules.pullback (Spec.map a)).map eR.hom := by
  unfold coefficientPullbackCarrierIso
  change (tilde.functor S).map
    ((tilde.fullyFaithfulFunctor (R := S)).preimage _) ≫ _ = _
  rw [Functor.FullyFaithful.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Evaluate inverse cancellation without unfolding the underlying sheaf isomorphism. -/
private theorem sheafIso_hom_inv_apply {X : Scheme.{u}} {A B : X.Modules}
    (e : A ≅ B) (U : X.Opens) (x : A.val.obj (op U)) :
    e.inv.val.app (op U) (e.hom.val.app (op U) x) = x :=
  congrArg (fun q => q.val.app (op U) x) e.hom_inv_id

/-- The affine free-source comparison sends each original coefficient
basis vector to the same named actual free section. -/
private theorem freeAffineSource_single (R : CommRingCat.{u}) (m : ℕ)
    (a : Fin m) (r : R) :
    (SchemeDescent.freeModuleSheafAffineIso R m).inv.val.app (op ⊤)
      (StructureSheaf.toOpenₗ R (ModuleCat.of R (Fin m → R)) ⊤ (Pi.single a r)) =
      (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf)
        (⟨a⟩ : ULift.{u} (Fin m))).val.app (op ⊤) ((Scheme.ΓSpecIso R).inv r) := by
  classical
  let g : ModuleCat.of R R ⟶ ModuleCat.of R (Fin m → R) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (Fin m → R) (Pi.single a 1))
  have coeff : g r = Pi.single a r := by
    ext b
    change r * (Pi.single a (1 : R) : Fin m → R) b = (Pi.single a r : Fin m → R) b
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have natural := congrArg (fun q => q r) (tilde.toOpen_map_app g ⊤)
  change (tilde.map g).val.app (op ⊤) ((Scheme.ΓSpecIso R).inv r) =
    StructureSheaf.toOpenₗ R (ModuleCat.of R (Fin m → R)) ⊤ (g r) at natural
  rw [coeff] at natural
  have gen := congrArg (fun q => q.val.app (op ⊤) ((Scheme.ΓSpecIso R).inv r))
    (freeModuleSheafAffineIso_ιFree R m a)
  change (SchemeDescent.freeModuleSheafAffineIso R m).hom.val.app (op ⊤)
      ((SheafOfModules.ιFree (R := (Spec R).ringCatSheaf)
        (⟨a⟩ : ULift.{u} (Fin m))).val.app (op ⊤) ((Scheme.ΓSpecIso R).inv r)) =
    (tilde.map g).val.app (op ⊤) ((Scheme.ΓSpecIso R).inv r) at gen
  have eq := gen.trans natural
  exact (congrArg ((SchemeDescent.freeModuleSheafAffineIso R m).inv.val.app (op ⊤))
    eq.symm).trans (sheafIso_hom_inv_apply (SchemeDescent.freeModuleSheafAffineIso R m) ⊤ _)

/-- The affine source and actual finite-free section coordinates agree
on every coefficient vector, including the canonical coefficient-ring map. -/
private theorem freeAffineSource_coordinates (R : CommRingCat.{u}) (m : ℕ)
    (x : Fin m → R) :
    SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m
      ((SchemeDescent.freeModuleSheafAffineIso R m).inv.val.app (op ⊤)
        (StructureSheaf.toOpenₗ R (ModuleCat.of R (Fin m → R)) ⊤ x)) =
      fun a => (Scheme.ΓSpecIso R).inv (x a) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, map_sum, map_sum]
  calc
    _ = ∑ a : Fin m, Pi.single a ((Scheme.ΓSpecIso R).inv (x a)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (congrArg (SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m)
        (freeAffineSource_single R m a (x a))).trans
          (SchemeDescent.freeModuleSheafSectionsEquiv_ιFree (Spec R) ⊤ m a _)
    _ = _ := Finset.univ_sum_single _

/-- The inverse actual free coordinates recover the same affine-source
section used by the original-ring marking readout. -/
private theorem freeAffineSource_unit (R : CommRingCat.{u}) (m : ℕ)
    (x : Fin m → R) :
    (SchemeDescent.freeModuleSheafAffineIso R m).inv.val.app (op ⊤)
      (StructureSheaf.toOpenₗ R (ModuleCat.of R (Fin m → R)) ⊤ x) =
      (SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m).symm
        (fun a => (Scheme.ΓSpecIso R).inv (x a)) :=
  (SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m).apply_eq_iff_eq_symm_apply.mp
    (freeAffineSource_coordinates R m x)

/-- Coefficient recovery sends the scalar-extension unit to the actual
pullback-unit section under the two original sheaf identifications. -/
private theorem coefficientPullbackCarrierIso_unit {R S : CommRingCat.{u}} (a : R ⟶ S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {E : (Spec R).Modules}
    (eR : tilde M ≅ E)
    (eS : tilde N ≅ (Scheme.Modules.pullback (Spec.map a)).obj E) (x : M) :
    eS.hom.val.app (op ⊤)
      (StructureSheaf.toOpenₗ S N ⊤
        ((coefficientPullbackCarrierIso a eR eS).hom ((1 : S) ⊗ₜ[R, a.hom] x))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)).unit.app E).val.app (op ⊤)
        (eR.hom.val.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ x)) := by
  let t := StructureSheaf.toOpenₗ S ((ModuleCat.extendScalars a.hom).obj M) ⊤
    ((1 : S) ⊗ₜ[R, a.hom] x)
  have natural :
      (tilde.map (coefficientPullbackCarrierIso a eR eS).hom).val.app (op ⊤) t =
      StructureSheaf.toOpenₗ S N ⊤
        ((coefficientPullbackCarrierIso a eR eS).hom ((1 : S) ⊗ₜ[R, a.hom] x)) :=
    congrArg (fun q => q ((1 : S) ⊗ₜ[R, a.hom] x))
      (tilde.toOpen_map_app (coefficientPullbackCarrierIso a eR eS).hom ⊤)
  have unit := affineTildePullbackIso_unit_top a M x
  have inverse : ((tildePullbackIso a).app M).inv.val.app (op ⊤) t =
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)).unit.app (tilde M)).val.app
        (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ x)) := by
    change _ = _ at unit
    exact (congrArg (((tildePullbackIso a).app M).inv.val.app (op ⊤)) unit.symm).trans
      (sheafIso_hom_inv_apply ((tildePullbackIso a).app M) ⊤ _)
  have diagram := congrArg (fun q => q.val.app (op ⊤) t)
    (coefficientPullbackCarrierIso_diagram a eR eS)
  have un := congrArg (fun q => q.val.app (op ⊤)
    (StructureSheaf.toOpenₗ R M ⊤ x))
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)).unit.naturality eR.hom)
  calc
    _ = eS.hom.val.app (op ⊤)
        ((tilde.map (coefficientPullbackCarrierIso a eR eS).hom).val.app (op ⊤) t) :=
      congrArg (eS.hom.val.app (op ⊤)) natural.symm
    _ = ((Scheme.Modules.pullback (Spec.map a)).map eR.hom).val.app (op ⊤)
        (((tildePullbackIso a).app M).inv.val.app (op ⊤) t) := diagram
    _ = ((Scheme.Modules.pullback (Spec.map a)).map eR.hom).val.app (op ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)).unit.app (tilde M)).val.app
          (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ x))) :=
      congrArg (((Scheme.Modules.pullback (Spec.map a)).map eR.hom).val.app (op ⊤)) inverse
    _ = _ := un.symm


/-- Abstract tensor normalization protects the concrete coefficient carriers
from reduction of their affine-equivalence construction. -/
@[irreducible] private def coefficientPullbackTensorIso {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {E : (Spec (CommRingCat.of R)).Modules}
    (eR : tilde (R := CommRingCat.of R) M ≅ E)
    (eS : tilde (R := CommRingCat.of S) N ≅ (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj E) :
    (S ⊗[R] M) ≃ₗ[S] N :=
  (CoefficientDescent.extendScalarsTensorIso (B := S) M).symm.toLinearEquiv.trans
    (coefficientPullbackCarrierIso (CommRingCat.ofHom (algebraMap R S)) eR eS).toLinearEquiv


/-- Tensor normalization preserves the same actual pullback-unit section. -/
private theorem coefficientPullbackTensorIso_unit {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {E : (Spec (CommRingCat.of R)).Modules}
    (eR : tilde (R := CommRingCat.of R) M ≅ E)
    (eS : tilde (R := CommRingCat.of S) N ≅ (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj E) (x : M) :
    eS.hom.val.app (op ⊤)
      (StructureSheaf.toOpenₗ S N ⊤
        (coefficientPullbackTensorIso eR eS ((1 : S) ⊗ₜ[R] x))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))).unit.app E).val.app (op ⊤)
          (eR.hom.val.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ x)) := by
  have normal : (CoefficientDescent.extendScalarsTensorIso (B := S) M).inv
      ((1 : S) ⊗ₜ[R] x) =
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M x :=
    (CoefficientDescent.extendScalarsTensorIso (B := S) M).toLinearEquiv.symm_apply_eq.mpr
      (CoefficientDescent.extendScalarsTensorIso_unit (B := S) M x).symm
  unfold coefficientPullbackTensorIso
  change eS.hom.val.app (op ⊤)
    (StructureSheaf.toOpenₗ S N ⊤
      ((coefficientPullbackCarrierIso (CommRingCat.ofHom (algebraMap R S)) eR eS).hom
        ((CoefficientDescent.extendScalarsTensorIso (B := S) M).inv ((1 : S) ⊗ₜ[R] x)))) = _
  rw [normal]
  exact coefficientPullbackCarrierIso_unit (CommRingCat.ofHom (algebraMap R S)) eR eS x

/-- Top-open section pull is precisely the actual adjunction-unit map. -/
private theorem affinePullbackSectionsMap_top {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hX : IsAffineOpen (⊤ : X.Opens)) (hY : IsAffineOpen (⊤ : Y.Opens))
    (E : X.Modules) (x : E.val.obj (op ⊤)) :
    affinePullbackSectionsMap f E ⟨⊤, hX⟩ ⟨⊤, hY⟩ le_top x =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).val.app (op ⊤) x := by
  rw [affinePullbackSectionsMap_apply]
  have eq : (homOfLE (show (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)).op =
      𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
  rw [eq]
  exact congrArg (fun q => q
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).val.app (op ⊤) x))
    (((Scheme.Modules.pullback f).obj E).presheaf.map_id (op ⊤))

/-- The actual spectrum pullback of coefficients is normalized by the
canonical `ΓSpecIso` maps on both coefficient rings. -/
private theorem spectrumPullbackCoefficient {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).appLE ⊤ ⊤ le_top
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
        (Scheme.ΓSpecIso (CommRingCat.of S)).inv (algebraMap R S r) := by
  have h := congrArg (fun q => q r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S)))
  change (Scheme.ΓSpecIso (CommRingCat.of S)).inv (algebraMap R S r) =
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) at h
  have app : (Spec.map (CommRingCat.ofHom (algebraMap R S))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop := by
    exact (Scheme.Hom.app_eq_appLE (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (U := ⊤)).symm
  rw [app]
  exact h.symm

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
variable {sig : Signature.{u}} (P : AffineLawPresentation k sig)
variable (generators rank : sig.SortType → ℕ) (c : k →+* R) [Algebra R S]

/-- The composite spectrum base map is the spectrum of the composite
coefficient map. This explicit normalization retains the original pullback. -/
theorem schemeMarkedScalarPullback_baseMap :
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ Spec.map (CommRingCat.ofHom c) =
      Spec.map (CommRingCat.ofHom ((algebraMap R S).comp c)) :=
  (Spec.map_comp (CommRingCat.ofHom c) (CommRingCat.ofHom (algebraMap R S))).symm


/-- Equality of the base-map expressions transports only the Law proof;
the actual carrier sheaves, primitive operations and marking maps are retained. -/
def schemeMarkedBaseMapCongrObj {X : Scheme.{u}}
    {b d : X ⟶ Spec (CommRingCat.of k)} (h : b = d)
    (A : SchemeMarkedRealization P generators rank b) :
    SchemeMarkedRealization P generators rank d :=
  ⟨{ realization := ⟨A.obj.realization.obj,
        ⟨A.obj.realization.property.1, h ▸ A.obj.realization.property.2⟩⟩
     marking := A.obj.marking }, A.property⟩

/-- Actual pullback along `Spec S → Spec R`, with its coefficient-base-map
expression normalized explicitly to the composite ring homomorphism.
The original carrier sheaves, operations and marking morphisms are retained. -/
def schemeMarkedScalarPullback
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c))) :
    SchemeMarkedRealization P generators rank
      (Spec.map (CommRingCat.ofHom ((algebraMap R S).comp c))) :=
  schemeMarkedBaseMapCongrObj P generators rank (schemeMarkedScalarPullback_baseMap c)
    ((schemeMarkedPullback P generators rank
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) (Spec.map (CommRingCat.ofHom c))).obj A)

/-- Coefficient carriers of actual geometric pullback are scalar
extensions of the original coefficient carriers. The comparison is recovered
from the canonical tilde pullback and the two actual realization counits. -/
def schemeMarkedScalarPullbackCarrierIso
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    (S ⊗[R] (schemeMarkedCoefficients P generators rank c A).val.realization.obj.carrier s) ≃ₗ[S]
      (schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
        (schemeMarkedScalarPullback P generators rank c A)).val.realization.obj.carrier s :=
  coefficientPullbackTensorIso
    (schemeMarkedCoefficientCarrierIso P generators rank c A s)
    (schemeMarkedCoefficientCarrierIso P generators rank ((algebraMap R S).comp c)
      (schemeMarkedScalarPullback P generators rank c A) s)

/-- The coefficient readout uses exactly the named actual global sections,
with coefficients mapped through the canonical spectrum section-ring map. -/
theorem schemeMarkedCoefficients_sections_marking
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) (x : Fin (generators s) → R) :
    (schemeMarkedCoefficientSectionsIso P generators rank c A s).hom
      ((schemeMarkedCoefficients P generators rank c A).val.marking s x) =
      (A.obj.marking s).val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of R)) ⊤
          (generators s)).symm (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a))) := by
  change (schemeMarkedCoefficientSectionsIso P generators rank c A s).hom
    (schemeMarkingCoefficientMap P generators rank c A s x) = _
  rw [schemeMarkedCoefficientSectionsIso_marking, freeAffineSource_unit]

/-- The actual coefficient carrier comparison sends each unit tensor to
the original scheme adjunction-unit section, through its original counits. -/
theorem schemeMarkedScalarPullbackCarrierIso_unit
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType)
    (x : (schemeMarkedCoefficients P generators rank c A).val.realization.obj.carrier s) :
    (schemeMarkedCoefficientSectionsIso P generators rank ((algebraMap R S).comp c)
      (schemeMarkedScalarPullback P generators rank c A) s).hom
        (schemeMarkedScalarPullbackCarrierIso P generators rank c A s ((1 : S) ⊗ₜ[R] x)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))).unit.app
          (A.obj.realization.obj.carrier s)).val.app (op ⊤)
            ((schemeMarkedCoefficientSectionsIso P generators rank c A s).hom x) :=
  coefficientPullbackTensorIso_unit
    (schemeMarkedCoefficientCarrierIso P generators rank c A s)
    (schemeMarkedCoefficientCarrierIso P generators rank ((algebraMap R S).comp c)
      (schemeMarkedScalarPullback P generators rank c A) s) x

/-- The actual geometric pullback marking over `S` is the scalar extension
of the recovered original `R^m` marking, on every original coefficient vector. -/
theorem schemeMarkedScalarPullbackCarrierIso_marking_unit
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) (x : Fin (generators s) → R) :
    schemeMarkedScalarPullbackCarrierIso P generators rank c A s
      ((1 : S) ⊗ₜ[R] ((schemeMarkedCoefficients P generators rank c A).val.marking s x)) =
      (schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
        (schemeMarkedScalarPullback P generators rank c A)).val.marking s
          (fun a => algebraMap R S (x a)) := by
  apply (schemeMarkedCoefficientSectionsIso P generators rank ((algebraMap R S).comp c)
    (schemeMarkedScalarPullback P generators rank c A) s).toLinearEquiv.injective
  change (schemeMarkedCoefficientSectionsIso P generators rank ((algebraMap R S).comp c)
    (schemeMarkedScalarPullback P generators rank c A) s).hom
      (schemeMarkedScalarPullbackCarrierIso P generators rank c A s
        ((1 : S) ⊗ₜ[R] ((schemeMarkedCoefficients P generators rank c A).val.marking s x))) =
    (schemeMarkedCoefficientSectionsIso P generators rank ((algebraMap R S).comp c)
      (schemeMarkedScalarPullback P generators rank c A) s).hom
        ((schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
          (schemeMarkedScalarPullback P generators rank c A)).val.marking s
            (fun a => algebraMap R S (x a)))
  rw [schemeMarkedScalarPullbackCarrierIso_unit,
    schemeMarkedCoefficients_sections_marking, schemeMarkedCoefficients_sections_marking]
  have unit := schemeMarkedPullback_marking_unit P generators rank
    (Spec.map (CommRingCat.ofHom (algebraMap R S))) A
    ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ le_top s
      (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a))
  calc
    _ = affinePullbackSectionsMap (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (A.obj.realization.obj.carrier s) ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ le_top
          ((A.obj.marking s).val.app (op ⊤)
            ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of R)) ⊤
              (generators s)).symm
                (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a)))) :=
      (affinePullbackSectionsMap_top (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (isAffineOpen_top (Spec (CommRingCat.of R))) (isAffineOpen_top (Spec (CommRingCat.of S)))
        (A.obj.realization.obj.carrier s)
        ((A.obj.marking s).val.app (op ⊤)
          ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of R)) ⊤
            (generators s)).symm
              (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a))))).symm
    _ = ((schemeMarkedScalarPullback P generators rank c A).obj.marking s).val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of S)) ⊤
          (generators s)).symm (fun a =>
            (Spec.map (CommRingCat.ofHom (algebraMap R S))).appLE ⊤ ⊤ le_top
              ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a)))) := unit.symm
    _ = _ := congrArg
      (((schemeMarkedScalarPullback P generators rank c A).obj.marking s).val.app (op ⊤))
        (congrArg (SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of S)) ⊤
          (generators s)).symm (funext fun a => spectrumPullbackCoefficient (S := S) (x a)))

/-- The actual original-ring marking square commutes under arbitrary
scalar extension, with the canonical named finite-free source comparison. -/
theorem schemeMarkedScalarPullbackCarrierIso_marking
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    (schemeMarkedScalarPullbackCarrierIso P generators rank c A s).toLinearMap.comp
      (((schemeMarkedCoefficients P generators rank c A).val.marking s).baseChange S) =
      ((schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
        (schemeMarkedScalarPullback P generators rank c A)).val.marking s).comp
          (TensorProduct.piScalarRight R S S (Fin (generators s))).toLinearMap := by
  let g := (schemeMarkedScalarPullbackCarrierIso P generators rank c A s).toLinearMap.comp
    (((schemeMarkedCoefficients P generators rank c A).val.marking s).baseChange S)
  let h := ((schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
    (schemeMarkedScalarPullback P generators rank c A)).val.marking s).comp
      (TensorProduct.piScalarRight R S S (Fin (generators s))).toLinearMap
  have unit (x : Fin (generators s) → R) : g ((1 : S) ⊗ₜ[R] x) = h ((1 : S) ⊗ₜ[R] x) := by
    simpa only [g, h, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_one] using
      schemeMarkedScalarPullbackCarrierIso_marking_unit P generators rank c A s x
  change g = h
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r x =>
    have hr : r ⊗ₜ[R] x = r • ((1 : S) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, unit]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- For every ring map `R → S`, the actual geometric pullback read over
`S` has exactly the scalar extension of the original `R^m` marking kernel.
Finite projectivity supplies the splitting; flatness is not assumed. -/
theorem schemeMarkedScalarPullback_kernel_baseChange
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) :
    let original := schemeMarkedCoefficients P generators rank c A
    let geometric := schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
      (schemeMarkedScalarPullback P generators rank c A)
    let source := TensorProduct.piScalarRight R S S (Fin (generators s))
    let kernelMap := source.toLinearMap.comp
      ((affineMarkingKernel P generators rank original s).subtype.baseChange S)
    Function.Injective kernelMap ∧
      LinearMap.range kernelMap = affineMarkingKernel P generators rank geometric s := by
  let original := schemeMarkedCoefficients P generators rank c A
  let geometric := schemeMarkedCoefficients P generators rank ((algebraMap R S).comp c)
    (schemeMarkedScalarPullback P generators rank c A)
  let source := TensorProduct.piScalarRight R S S (Fin (generators s))
  let K := affineMarkingKernel P generators rank original s
  let j := K.subtype.baseChange S
  let marking := (original.val.marking s).baseChange S
  let carrier := schemeMarkedScalarPullbackCarrierIso (S := S) P generators rank c A s
  have square : carrier.toLinearMap.comp marking =
      (geometric.val.marking s).comp source.toLinearMap :=
    schemeMarkedScalarPullbackCarrierIso_marking P generators rank c A s
  obtain ⟨injective, exactness⟩ := schemeMarkedCoefficients_kernel_baseChange P generators rank c A s S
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
      apply carrier.injective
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
