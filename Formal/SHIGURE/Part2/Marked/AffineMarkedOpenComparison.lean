import Formal.SHIGURE.Part2.Marked.AllSchemeChartComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedCoefficientPullback
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence

/-! # Actual marked affine-open comparison

Definitions 6.3, Construction 6.4, and Theorem 6.5 compare the original
marked sheaf realization with the associated sheaf of its actual affine
sections. Coefficient recovery uses the canonical spectrum section-ring
isomorphism and retains all named generators.

## Implementation notes

Scalar extension is first compared over the top open of the canonical
spectrum, then reflected along its canonical ring isomorphism. The
algebra-instance transport is isolated in an abstract tensor-structure
helper so that concrete affine pullbacks need no large equality reduction.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped TensorProduct ChangeOfRings
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- An actual realization isomorphism which preserves the original
marking maps lifts to the original marked category. Preservation by the
inverse follows from the carrier inverse identities. -/
def schemeMarkedIsoOfRealizationIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (A B : SchemeMarkedRealization P generators rank b)
    (e : A.obj.realization ≅ B.obj.realization)
    (preserves : ∀ s, A.obj.marking s ≫ e.hom.hom.onSort s = B.obj.marking s) : A ≅ B := by
  let hom : A ⟶ B := ObjectProperty.homMk ⟨e.hom, preserves⟩
  let inverse : B ⟶ A := ObjectProperty.homMk
    { realization := e.inv
      preserves := fun s => by
        have identity : e.hom.hom.onSort s ≫ e.inv.hom.onSort s = 𝟙 _ :=
          congrArg (fun q : A.obj.realization ⟶ A.obj.realization => q.hom.onSort s) e.hom_inv_id
        have h := congrArg (fun q => q ≫ e.inv.hom.onSort s) (preserves s)
        dsimp only at h
        rw [Category.assoc, identity, Category.comp_id] at h
        exact h.symm }
  exact
    { hom := hom
      inv := inverse
      hom_inv_id := (schemeMarked_hom_subsingleton P generators rank A A).elim _ _
      inv_hom_id := (schemeMarked_hom_subsingleton P generators rank B B).elim _ _ }

/-- An actual marking-preserving affine realization isomorphism induces
an actual marked sheaf isomorphism through the unchanged associated-sheaf
functor and the canonical named free sources. -/
def affineMarkedToSchemeIso {R : Type u} [CommRing R] {c : k →+* R}
    (A B : AffineMarkedRealization P generators rank c)
    (e : A.val.realization ≅ B.val.realization)
    (preserves : ∀ s, (e.hom.hom.onSort s).comp (A.val.marking s) = B.val.marking s) :
    affineMarkedToScheme P generators rank A ≅ affineMarkedToScheme P generators rank B := by
  apply schemeMarkedIsoOfRealizationIso P generators rank _ _
    ((affineSchemeRealizationFunctor (R := CommRingCat.of R) P rank c).mapIso e)
  intro s
  let T := tilde.functor (CommRingCat.of R)
  change ((freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫
      T.map (ModuleCat.ofHom (A.val.marking s))) ≫
        T.map (ModuleCat.ofHom (e.hom.hom.onSort s)) =
      (freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫
        T.map (ModuleCat.ofHom (B.val.marking s))
  rw [Category.assoc, ← T.map_comp]
  congr 1
  apply congrArg T.map
  apply ModuleCat.hom_ext
  exact preserves s

/-- The actual affine equivalence counit also preserves the original
marking, whose coefficient readout used the same named free source. -/
def affineMarkedCoefficientsCounitIso {R : CommRingCat.{u}} (c : k →+* R)
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c))) :
    affineMarkedToScheme P generators rank (schemeMarkedCoefficients P generators rank c A) ≅ A := by
  apply schemeMarkedIsoOfRealizationIso P generators rank _ _
    ((affineSchemeRealizationEquivalence P rank c).counitIso.app A.obj.realization)
  intro s
  exact schemeMarkingCoefficientMap_marking P generators rank c A s

/-- A coefficient-ring isomorphism reflects actual tensor-structure
isomorphisms through its inverse scalar extension and the canonical
scalar tower and unit comparisons. The irreducible implementation keeps
scalar-tower reductions behind the marking theorem API. -/
@[irreducible] def reflectTensorIsoAlongRingEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R ≃+* S) (scalar : algebraMap R S = r.toRingHom)
    (A B : TensorStructure R sig)
    (e : TensorRealization.extendStructure R S A ≅ TensorRealization.extendStructure R S B) : A ≅ B := by
  letI : Algebra S R := r.symm.toRingHom.toAlgebra
  letI : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun x => by
    change x = r.symm (algebraMap R S x)
    rw [scalar]
    exact (r.symm_apply_apply x).symm
  exact (TensorRealization.structureScalarTower (k := R) (R := S) (S := R) A ≪≫
      TensorRealization.structureScalarUnit A).symm ≪≫
    (TensorRealization.extendStructureFunctor S R sig).mapIso e ≪≫
      TensorRealization.structureScalarTower (k := R) (R := S) (S := R) B ≪≫
        TensorRealization.structureScalarUnit B

/-- Reflection along a coefficient-ring isomorphism preserves each
original marked vector whenever the given extended isomorphism preserves
its actual extension-unit tensor. -/
theorem reflectTensorIsoAlongRingEquiv_marking {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    (r : R ≃+* S) (scalar : algebraMap R S = r.toRingHom)
    (A B : TensorStructure R sig)
    (e : TensorRealization.extendStructure R S A ≅ TensorRealization.extendStructure R S B)
    (qA : ∀ s, (Fin (generators s) → R) →ₗ[R] A.carrier s)
    (qB : ∀ s, (Fin (generators s) → R) →ₗ[R] B.carrier s)
    (marked : ∀ s x, e.hom.onSort s ((1 : S) ⊗ₜ[R] qA s x) = (1 : S) ⊗ₜ[R] qB s x)
    (s : sig.SortType) (x : Fin (generators s) → R) :
    (reflectTensorIsoAlongRingEquiv r scalar A B e).hom.onSort s (qA s x) = qB s x := by
  unfold reflectTensorIsoAlongRingEquiv
  letI : Algebra S R := r.symm.toRingHom.toAlgebra
  letI : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun y => by
    change y = r.symm (algebraMap R S y)
    rw [scalar]
    exact (r.symm_apply_apply y).symm
  let left := TensorRealization.structureScalarTower (k := R) (R := S) (S := R) A ≪≫
    TensorRealization.structureScalarUnit A
  let right := TensorRealization.structureScalarTower (k := R) (R := S) (S := R) B ≪≫
    TensorRealization.structureScalarUnit B
  have leftUnit (z : A.carrier s) :
      left.hom.onSort s ((1 : R) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] z)) = z := by
    change TensorRealization.scalarUnit
      (TensorRealization.scalarTower ((1 : R) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] z))) = z
    rw [TensorRealization.scalarTower_tmul, one_smul,
      TensorRealization.scalarUnit_tmul, one_smul]
  have rightUnit (z : B.carrier s) :
      right.hom.onSort s ((1 : R) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] z)) = z := by
    change TensorRealization.scalarUnit
      (TensorRealization.scalarTower ((1 : R) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] z))) = z
    rw [TensorRealization.scalarTower_tmul, one_smul,
      TensorRealization.scalarUnit_tmul, one_smul]
  have inverse : left.inv.onSort s (qA s x) =
      (1 : R) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] qA s x) := by
    apply (tensorStructureIsoOnSort left s).injective
    exact ((tensorStructureIsoOnSort left s).apply_symm_apply _).trans (leftUnit _).symm
  change right.hom.onSort s
    ((e.hom.onSort s).baseChange R (left.inv.onSort s (qA s x))) = qB s x
  rw [inverse, LinearMap.baseChange_tmul, marked, rightUnit]

/-- At the top open the original coefficient interpretation is the
actual map on global sections of the base-scheme morphism. -/
theorem sectionBaseMap_top_eq_specRingHom {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) :
    sectionBaseMap b ⊤ = schemeSpecRingHom (CommRingCat.of k) b := by
  ext r
  change (T.presheaf.map (𝟙 (.op ⊤))) (b.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)) = _
  rw [T.presheaf.map_id]
  rfl

/-- The canonical affine chart pulls back its actual section ring by the
canonical spectrum global-section map. -/
theorem affineFromSpec_appLE_self {T : Scheme.{u}} (U : T.affineOpens)
    (inside : (⊤ : (Spec Γ(T, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1) :
    U.property.fromSpec.appLE U.1 ⊤ inside = (Scheme.ΓSpecIso Γ(T, U.1)).inv := by
  change U.property.fromSpec.app U.1 ≫
    (Spec Γ(T, U.1)).presheaf.map (homOfLE inside).op = _
  rw [U.property.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have arrows : (eqToHom U.property.fromSpec_preimage_self).op ≫ (homOfLE inside).op = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [arrows, CategoryTheory.Functor.map_id, Category.comp_id]

/-- A spectrum map reads the original ring map followed by the canonical
spectrum section-ring comparison. -/
theorem schemeSpecRingHom_specMap {A B : CommRingCat.{u}} (f : A ⟶ B) :
    schemeSpecRingHom A (Spec.map f) = (Scheme.ΓSpecIso B).inv.hom.comp f.hom := by
  simpa only [Category.id_comp, schemeSpecRingHom, Scheme.Hom.id_appTop, Category.comp_id] using
    (schemeSpecRingHom_spec_comp (𝟙 (Spec B)) f)

/-- The canonical map of an actual affine open lies over the coefficient
map on precisely that original open, with no new coefficient choice. -/
theorem affineFromSpec_base {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (U : T.affineOpens) :
    U.property.fromSpec ≫ b = Spec.map (CommRingCat.ofHom (sectionBaseMap b U.1)) := by
  apply schemeSpecRingHom_injective (CommRingCat.of k)
  rw [schemeSpecRingHom_specMap]
  have inside : (⊤ : (Spec Γ(T, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1 := by
    rw [U.property.fromSpec_preimage_self]
  have coefficients := sectionBaseMap_appLE U.property.fromSpec b inside
  rw [affineFromSpec_appLE_self U inside, sectionBaseMap_top_eq_specRingHom] at coefficients
  exact coefficients.symm

/-- The original-ring coefficient readout recovers the actual top-open
section structure after its canonical spectrum section-ring extension. -/
def schemeMarkedCoefficientsTopSectionsIso {R : CommRingCat.{u}}
    (c : k →+* R)
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c))) :
    TensorRealization.extendStructure R Γ(Spec (R), ⊤)
        (schemeMarkedCoefficients P generators rank c A).val.realization.obj ≅
      (schemeMarkedAffineSections P generators rank A ⟨⊤, isAffineOpen_top _⟩).val.realization.obj :=
  affineOpenSectionsStructureIso (R := R)
    (schemeMarkedCoefficients P generators rank c A).val.realization.obj
      ⟨⊤, isAffineOpen_top _⟩ ≪≫
    (sectionsStructureFunctor ⊤).mapIso
      ((schemeRealizationProperty P rank (Spec.map (CommRingCat.ofHom c))).ι.mapIso
        ((affineSchemeRealizationEquivalence P rank c).counitIso.app A.obj.realization))

/-- On unit tensors the original-ring readout section comparison is the
actual original carrier counit, evaluated on its unchanged coefficient. -/
theorem schemeMarkedCoefficientsTopSectionsIso_unit {R : CommRingCat.{u}}
    (c : k →+* R)
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) (x : (schemeMarkedCoefficients P generators rank c A).val.realization.obj.carrier s) :
    (schemeMarkedCoefficientsTopSectionsIso P generators rank c A).hom.onSort s
        ((1 : Γ(Spec (R), ⊤)) ⊗ₜ[R] x) =
      (schemeMarkedCoefficientSectionsIso P generators rank c A s).hom x := by
  change (schemeMarkedCoefficientCarrierIso P generators rank c A s).hom.val.app (.op ⊤)
    ((affineOpenTensorSectionsIso (R := R) ⟨⊤, isAffineOpen_top _⟩
      ((schemeMarkedCoefficients P generators rank c A).val.realization.obj.carrier s)).hom
        ((1 : Γ(Spec (R), ⊤)) ⊗ₜ[R] x)) = _
  rw [affineOpenTensorSectionsIso_unit]
  rfl

/-- The original-ring coefficient readout section comparison preserves
the actual marking with the canonical spectrum section coefficients. -/
theorem schemeMarkedCoefficientsTopSectionsIso_marking_unit {R : CommRingCat.{u}}
    (c : k →+* R)
    (A : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (s : sig.SortType) (x : Fin (generators s) → R) :
    (schemeMarkedCoefficientsTopSectionsIso P generators rank c A).hom.onSort s
        ((1 : Γ(Spec (R), ⊤)) ⊗ₜ[R]
          ((schemeMarkedCoefficients P generators rank c A).val.marking s x)) =
      (schemeMarkedAffineSections P generators rank A ⟨⊤, isAffineOpen_top _⟩).val.marking s
        (fun a => (Scheme.ΓSpecIso (R)).inv (x a)) := by
  rw [schemeMarkedCoefficientsTopSectionsIso_unit, schemeMarkedCoefficients_sections_marking]
  rfl

/-- The actual realization on the canonical spectrum of an affine open,
with precisely its original section-ring coefficient map. -/
def schemeMarkedOnAffine {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens) :
    SchemeMarkedRealization P generators rank
      (Spec.map (CommRingCat.ofHom (sectionBaseMap b U.1))) :=
  (schemeMarkedBaseCongrFunctor P generators rank (affineFromSpec_base b U)).obj
    ((schemeMarkedPullback P generators rank U.property.fromSpec b).obj A)

/-- The canonical affine chart has exactly the canonical spectrum scalar
structure on its top-open section ring. -/
theorem affineFromSpec_top_algebra {T : Scheme.{u}} (U : T.affineOpens)
    (inside : (⊤ : (Spec Γ(T, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1) :
    (U.property.fromSpec.appLE U.1 ⊤ inside).hom.toAlgebra =
      (inferInstance : Algebra Γ(T, U.1) Γ(Spec Γ(T, U.1), ⊤)) := by
  rw [affineFromSpec_appLE_self U inside]
  rw [← affineOpenCoefficientMap_top, affineOpenCoefficientMap_eq_algebraMap,
    toAlgebra_algebraMap]

/-- Transport an extended tensor structure along equality of its scalar
algebra instance, keeping the actual target structure fixed. -/
private def transportExtendedIso {R S : Type u} [CommRing R] [CommRing S]
    [canonical : Algebra R S] (actual : Algebra R S) (same : actual = canonical)
    (A : TensorStructure R sig) (B : TensorStructure S sig)
    (e : @TensorRealization.extendStructure R _ S _ actual sig A ≅ B) :
    @TensorRealization.extendStructure R _ S _ canonical sig A ≅ B := by
  subst actual
  exact e

section CoefficientChange

variable {X Y : Scheme.{u}} {b : X ⟶ Spec (CommRingCat.of k)} {c : Y ⟶ Spec (CommRingCat.of k)}
    (f : Y ⟶ X) (w : f ≫ b = c) (A : SchemeMarkedRealization P generators rank b)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    [coefficients : Algebra Γ(X, U.1) Γ(Y, V.1)]
    (scalars : (f.appLE U.1 V.1 inside).hom.toAlgebra = coefficients)

include inside scalars in
/-- Change the scalar instance of the section comparison before the affine test
and its coefficient map are specialized. -/
private def pullbackSectionsWithScalars :
    TensorRealization.extendStructure Γ(X, U.1) Γ(Y, V.1)
      (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
      (schemeMarkedAffineSections P generators rank
        ((schemeMarkedBaseCongrFunctor P generators rank w).obj
          ((schemeMarkedPullback P generators rank f b).obj A)) V).val.realization.obj :=
  transportExtendedIso (canonical := coefficients) _ scalars _ _
    (schemeMarkedPullbackSectionsIso P generators rank f A U V inside)

/-- The changed section comparison takes unit tensors to the marked section
with coefficients read through the specified ring map. -/
private theorem pullbackSectionsWithScalars_marking (j : Γ(X, U.1) → Γ(Y, V.1))
    (hj : ∀ z, (f.appLE U.1 V.1 inside) z = j z)
    (s : sig.SortType) (x : Fin (generators s) → Γ(X, U.1)) :
    (pullbackSectionsWithScalars P generators rank f w A U V inside scalars).hom.onSort s
        ((1 : Γ(Y, V.1)) ⊗ₜ[Γ(X, U.1)] ((schemeMarkedAffineSections P generators rank A U).val.marking s x)) =
      (schemeMarkedAffineSections P generators rank
        ((schemeMarkedBaseCongrFunctor P generators rank w).obj
          ((schemeMarkedPullback P generators rank f b).obj A)) V).val.marking s (fun i => j (x i)) := by
  subst coefficients
  have h := schemeMarkedPullbackSectionsIso_marking_unit P generators rank f A U V inside s x
  exact h.trans (congrArg ((schemeMarkedAffineSections P generators rank
    ((schemeMarkedPullback P generators rank f b).obj A) V).val.marking s)
    (funext fun i => hj (x i)))

end CoefficientChange

/-- Pullback to an affine open compares the original section structure
with the actual top sections over its spectrum, using the canonical scalars. -/
def schemeMarkedAffineTopPullbackIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens) :
    TensorRealization.extendStructure Γ(T, U.1) Γ(Spec Γ(T, U.1), ⊤)
        (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
      (schemeMarkedAffineSections P generators rank
        (schemeMarkedOnAffine P generators rank A U) ⟨⊤, isAffineOpen_top _⟩).val.realization.obj := by
  have inside : (⊤ : (Spec Γ(T, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1 := by
    rw [U.property.fromSpec_preimage_self]
  exact pullbackSectionsWithScalars P generators rank U.property.fromSpec (affineFromSpec_base b U)
    A U ⟨⊤, isAffineOpen_top _⟩ inside (affineFromSpec_top_algebra U inside)

/-- The affine top-section comparison preserves every named marking on
unit tensors, with its actual canonical spectrum coefficients. -/
theorem schemeMarkedAffineTopPullbackIso_marking_unit {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens)
    (s : sig.SortType) (x : Fin (generators s) → Γ(T, U.1)) :
    (schemeMarkedAffineTopPullbackIso P generators rank A U).hom.onSort s
      ((1 : Γ(Spec Γ(T, U.1), ⊤)) ⊗ₜ[Γ(T, U.1)]
        ((schemeMarkedAffineSections P generators rank A U).val.marking s x)) =
      (schemeMarkedAffineSections P generators rank
        (schemeMarkedOnAffine P generators rank A U) ⟨⊤, isAffineOpen_top _⟩).val.marking s
          (fun a => (Scheme.ΓSpecIso Γ(T, U.1)).inv (x a)) := by
  have inside : (⊤ : (Spec Γ(T, U.1)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.1 := by
    rw [U.property.fromSpec_preimage_self]
  exact pullbackSectionsWithScalars_marking P generators rank U.property.fromSpec (affineFromSpec_base b U)
    A U ⟨⊤, isAffineOpen_top _⟩ inside (affineFromSpec_top_algebra U inside) _
    (fun z => ConcreteCategory.congr_hom (affineFromSpec_appLE_self U inside) z) s x

/-- The canonical spectrum coefficient algebra is its canonical global
section-ring isomorphism. This scalar API is independent of any sheaf realization. -/
private theorem spectrumTop_algebraMap (R : CommRingCat.{u}) :
    algebraMap R Γ(Spec R, ⊤) =
      (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.toRingHom := by
  rw [← affineOpenCoefficientMap_eq_algebraMap (R := R) ⊤, affineOpenCoefficientMap_top]
  rfl

/-- Common scalar-extended coefficient comparison. Naming this composite
keeps its actual endpoints fixed when reflecting the original marking. -/
private def affineExtendedCoefficientIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens) :
    TensorRealization.extendStructure Γ(T, U.1) Γ(Spec Γ(T, U.1), ⊤)
      (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
    TensorRealization.extendStructure Γ(T, U.1) Γ(Spec Γ(T, U.1), ⊤)
      (schemeMarkedCoefficients P generators rank (sectionBaseMap b U.1)
        (schemeMarkedOnAffine P generators rank A U)).val.realization.obj :=
  schemeMarkedAffineTopPullbackIso P generators rank A U ≪≫
    (schemeMarkedCoefficientsTopSectionsIso P generators rank (sectionBaseMap b U.1)
      (schemeMarkedOnAffine P generators rank A U)).symm

/-- Reading coefficients of the actual affine restriction recovers the
original affine-open section structure, including its primitive operations.
The definition is irreducible to keep scalar-tower implementation details
out of comparisons of its marking API. -/
@[irreducible] def schemeMarkedAffineCoefficientIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens) :
    (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
      (schemeMarkedCoefficients P generators rank (sectionBaseMap b U.1)
        (schemeMarkedOnAffine P generators rank A U)).val.realization.obj :=
  reflectTensorIsoAlongRingEquiv
    (Scheme.ΓSpecIso Γ(T, U.1)).symm.commRingCatIsoToRingEquiv
    (spectrumTop_algebraMap Γ(T, U.1))
    (schemeMarkedAffineSections P generators rank A U).val.realization.obj
    (schemeMarkedCoefficients P generators rank (sectionBaseMap b U.1)
      (schemeMarkedOnAffine P generators rank A U)).val.realization.obj
    (affineExtendedCoefficientIso P generators rank A U)

/-- Computational API for scalar reflection of the actual affine-open
coefficient comparison. It exposes only the generic reflection construction. -/
private theorem schemeMarkedAffineCoefficientIso_eq {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens) :
    schemeMarkedAffineCoefficientIso P generators rank A U =
      reflectTensorIsoAlongRingEquiv
        (Scheme.ΓSpecIso Γ(T, U.1)).symm.commRingCatIsoToRingEquiv
        (spectrumTop_algebraMap Γ(T, U.1))
        (schemeMarkedAffineSections P generators rank A U).val.realization.obj
        (schemeMarkedCoefficients P generators rank (sectionBaseMap b U.1)
          (schemeMarkedOnAffine P generators rank A U)).val.realization.obj
        (affineExtendedCoefficientIso P generators rank A U) := by
  unfold schemeMarkedAffineCoefficientIso
  rfl

/-- Two tensor-structure comparisons with a common marked image recover
the same original vector. The proof keeps all carriers abstract. -/
private theorem tensorIso_comp_symm_apply {R : Type u} [CommRing R]
    {A B C : TensorStructure R sig} (e : A ≅ C) (f : B ≅ C)
    (s : sig.SortType) (x : A.carrier s) (y : B.carrier s) (z : C.carrier s)
    (hx : e.hom.onSort s x = z) (hy : f.hom.onSort s y = z) :
    (e ≪≫ f.symm).hom.onSort s x = y := by
  change (tensorStructureIsoOnSort f s).symm ((tensorStructureIsoOnSort e s) x) = y
  rw [show (tensorStructureIsoOnSort e s) x = z from hx,
    show z = (tensorStructureIsoOnSort f s) y from hy.symm,
    LinearEquiv.symm_apply_apply]

/-- Coefficient recovery on the original affine open preserves every
original named marked vector. -/
theorem schemeMarkedAffineCoefficientIso_marking {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens)
    (s : sig.SortType) (x : Fin (generators s) → Γ(T, U.1)) :
    (schemeMarkedAffineCoefficientIso P generators rank A U).hom.onSort s
        ((schemeMarkedAffineSections P generators rank A U).val.marking s x) =
      (schemeMarkedCoefficients P generators rank (sectionBaseMap b U.1)
        (schemeMarkedOnAffine P generators rank A U)).val.marking s x := by
  let R := Γ(T, U.1)
  let c := sectionBaseMap b U.1
  let D := schemeMarkedOnAffine P generators rank A U
  let C := schemeMarkedAffineSections P generators rank A U
  let E := schemeMarkedCoefficients P generators rank c D
  let e := affineExtendedCoefficientIso P generators rank A U
  have scalar := spectrumTop_algebraMap R
  have marked : ∀ t y, e.hom.onSort t ((1 : Γ(Spec R, ⊤)) ⊗ₜ[R] C.val.marking t y) =
      (1 : Γ(Spec R, ⊤)) ⊗ₜ[R] E.val.marking t y := by
    intro t y
    exact tensorIso_comp_symm_apply
      (schemeMarkedAffineTopPullbackIso P generators rank A U)
      (schemeMarkedCoefficientsTopSectionsIso P generators rank c D) t _ _ _
      (schemeMarkedAffineTopPullbackIso_marking_unit P generators rank A U t y)
      (schemeMarkedCoefficientsTopSectionsIso_marking_unit P generators rank c D t y)
  rw [schemeMarkedAffineCoefficientIso_eq]
  exact reflectTensorIsoAlongRingEquiv_marking generators
    (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv scalar
    C.val.realization.obj E.val.realization.obj e C.val.marking E.val.marking marked s x

/-- Abstract associated-sheaf reconstruction from an original marked
coefficient isomorphism, using the actual affine equivalence counit. -/
private def affineMarkedIsoOfCoefficientIso {R : CommRingCat.{u}} (c : k →+* R)
    (C : AffineMarkedRealization P generators rank c)
    (D : SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)))
    (e : C.val.realization.obj ≅ (schemeMarkedCoefficients P generators rank c D).val.realization.obj)
    (marked : ∀ s x, e.hom.onSort s (C.val.marking s x) =
      (schemeMarkedCoefficients P generators rank c D).val.marking s x) :
    affineMarkedToScheme P generators rank C ≅ D := by
  let E := schemeMarkedCoefficients P generators rank c D
  let e' : C.val.realization ≅ E.val.realization := ObjectProperty.isoMk _ e
  refine affineMarkedToSchemeIso P generators rank C E e' (fun s => ?_) ≪≫
    affineMarkedCoefficientsCounitIso P generators rank c D
  apply LinearMap.ext
  intro x
  exact marked s x

/-- The original actual section realization on an affine open recovers
its actual geometric restriction, preserving all original named markings. -/
def schemeMarkedAffineRestrictionIso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) (U : T.affineOpens) :
    affineMarkedToScheme P generators rank (schemeMarkedAffineSections P generators rank A U) ≅
      schemeMarkedOnAffine P generators rank A U := by
  exact affineMarkedIsoOfCoefficientIso P generators rank (sectionBaseMap b U.1)
    (schemeMarkedAffineSections P generators rank A U) (schemeMarkedOnAffine P generators rank A U)
    (schemeMarkedAffineCoefficientIso P generators rank A U)
    (schemeMarkedAffineCoefficientIso_marking P generators rank A U)

end
end SHIGURE.RealizationFamilies.Marked
