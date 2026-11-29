import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAlgebra

/-! # Affine quotients by the image of an original residual source

The original source is retained as a module mapping epimorphically onto
the associated module of an ideal. Annihilating that source is equivalent
to annihilating the original ideal. The resulting actual algebra quotient
is compared with the sheaf associated to the original ring quotient.
-/

noncomputable section

namespace SHIGURE.SchemeDescent.ResidualAlgebraAffineImageQuotients

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open AffineAlgebraIdeals
open SHIGURE.StackQuantities

universe u

/-- An epimorphic presentation detects whether a map annihilates the original ideal
inclusion. -/
private theorem kills_comp_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {E J M N : C} (q : E ⟶ J) [Epi q] (i : J ⟶ M) (f : M ⟶ N) :
    (q ≫ i) ≫ f = 0 ↔ i ≫ f = 0 := by
  constructor
  · intro h
    apply (cancel_epi q).1
    simpa only [Category.assoc, comp_zero] using h
  · intro h
    rw [Category.assoc, h, comp_zero]

/-- Taking the adjoint mate after the counit recovers the original map into the direct image. -/
private theorem mate_counit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
    {M : C} {N : D} (f : M ⟶ G.obj N) :
    adj.homEquiv M N (L.map f ≫ adj.counit.app N) = f := by
  rw [← adj.homEquiv_counit, Equiv.apply_symm_apply]

variable (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A]

/-- The tilde adjunction reads the underlying algebra comparison as the inverse affine
section map. -/
private theorem algebraUnderlyingIso_mate :
    tilde.adjunction.homEquiv (ModuleCat.of R A)
        (algebraUnderlyingModule (algebraSheaf R A)) (algebraUnderlyingIso R A).hom =
      (algebraSectionsIso R A).inv := by
  simp only [algebraUnderlyingIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, asIso_hom]
  exact mate_counit tilde.adjunction (algebraSectionsIso R A).inv

/-- The adjoint of the actual ideal inclusion is the original ideal subtype followed by the
affine section comparison. -/
private theorem idealInclusion_mate (I : Ideal A) :
    tilde.adjunction.homEquiv (ModuleCat.of R I)
        (algebraUnderlyingModule (algebraSheaf R A)) (idealInclusion R A I) =
      ModuleCat.ofHom (I.subtype.restrictScalars R) ≫ (algebraSectionsIso R A).inv := by
  unfold idealInclusion
  change tilde.adjunction.homEquiv (ModuleCat.of R I)
    (algebraUnderlyingModule (algebraSheaf R A))
      ((tilde.functor R).map (ModuleCat.ofHom (I.subtype.restrictScalars R)) ≫
        (algebraUnderlyingIso R A).hom) = _
  rw [Adjunction.homEquiv_naturality_left, algebraUnderlyingIso_mate]

/-- Killing the actual ideal inclusion kills each original ideal element
on global sections, with the canonical affine-section normalization. -/
theorem ideal_kills_global (I : Ideal A) {D : Under (Spec R).sheaf}
    (f : algebraSheaf R A ⟶ D)
    (h : idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map f = 0)
    (x : I) :
    f.right.val.app (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x.val) = 0 := by
  have hh := congrArg
    (tilde.adjunction.homEquiv (ModuleCat.of R I) (algebraUnderlyingModule D)) h
  rw [Adjunction.homEquiv_naturality_right, idealInclusion_mate] at hh
  have h0 : (moduleSpecΓFunctor (R := R)).map
      (0 : tilde (ModuleCat.of R I) ⟶ algebraUnderlyingModule D) = 0 := by
    ext x
    rfl
  have hz : tilde.adjunction.homEquiv (ModuleCat.of R I) (algebraUnderlyingModule D) 0 = 0 := by
    rw [Adjunction.homEquiv_unit, h0, comp_zero]
  rw [hz] at hh
  have he := congrArg (fun k : ModuleCat.of R I ⟶
      (moduleSpecΓFunctor (R := R)).obj (algebraUnderlyingModule D) => k.hom x) hh
  exact he

/-- A map to an affine spectrum is read through its global-section map and the original ΓSpec
comparison. -/
private theorem specGlobalHom_app {Z : Scheme.{u}} {B : CommRingCat.{u}}
    (f : Z ⟶ Spec B) :
    specGlobalHom f = (Scheme.ΓSpecIso B).inv ≫ f.appTop := by
  have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (specGlobalHom f)
  change (Scheme.ΓSpecIso B).inv ≫
    (specGlobalHom.symm (specGlobalHom f)).appTop = specGlobalHom f at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The B.7 representing equivalence and B.2 global point equivalence
give the actual affine algebra coordinates of a direct-image map. -/
def directImageHomEquiv {Z : Scheme.{u}} (g : Z ⟶ Spec R) :
    letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
    (algebraSheaf R A ⟶ directImageStructure g) ≃ (A →ₐ[R] Γ(Z, ⊤)) := by
  letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
  exact (QuasiCoherentAlgebra.affineHomEquiv
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) g).symm.trans
      (specOverPointEquiv (k := R) (Over.mk g) A)

/-- An algebra homomorphism induces the same sheaf map as direct image along its original
affine scheme map. -/
private theorem algebraSheafMap_specOverMap {B : Type u} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    algebraSheafMap R A φ = directImageStructureMap (specOverMap φ) := rfl

/-- The affine coordinates of a direct-image algebra map are its values on the original
global elements. -/
private theorem directImageHomEquiv_apply {Z : Scheme.{u}} (g : Z ⟶ Spec R)
    (f : algebraSheaf R A ⟶ directImageStructure g) (a : A) :
    letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
    directImageHomEquiv R A g f a =
      f.right.val.app (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
  letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
  let h := (QuasiCoherentAlgebra.affineHomEquiv
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) g).symm f
  have hf : f = directImageStructureMap h :=
    (Equiv.apply_symm_apply _ f).symm.trans
      (QuasiCoherentAlgebra.affineHomEquiv_eq _ h)
  change (specOverPointEquiv (k := R) (Over.mk g) A h) a = _
  rw [specOverPointEquiv_apply, specGlobalHom_app, hf]
  change h.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
    h.left.appLE ⊤ ⊤ _ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  simp [Scheme.Hom.appLE]

/-- Precomposition of direct-image algebra maps agrees with precomposition of their original
affine coordinates. -/
private theorem directImageHomEquiv_comp {B : Type u} [CommRing B] [Algebra R B]
    {Z : Scheme.{u}} (g : Z ⟶ Spec R) (φ : A →ₐ[R] B)
    (f : algebraSheaf R B ⟶ directImageStructure g) :
    letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
    directImageHomEquiv R A g (algebraSheafMap R A φ ≫ f) =
      (directImageHomEquiv R B g f).comp φ := by
  letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
  let h := (QuasiCoherentAlgebra.affineHomEquiv
    (Spec.map (CommRingCat.ofHom (algebraMap R B))) g).symm f
  have hf : directImageStructureMap h = f :=
    (QuasiCoherentAlgebra.affineHomEquiv_eq _ h).symm.trans (Equiv.apply_symm_apply _ f)
  have hh := QuasiCoherentAlgebra.affineHomEquiv_eq
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) (h ≫ specOverMap φ)
  rw [directImageStructureMap_comp, ← algebraSheafMap_specOverMap, hf] at hh
  have hi := congrArg (QuasiCoherentAlgebra.affineHomEquiv
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) g).symm hh
  rw [Equiv.symm_apply_apply] at hi
  change specOverPointEquiv (k := R) (Over.mk g) A
      ((QuasiCoherentAlgebra.affineHomEquiv
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) g).symm
        (algebraSheafMap R A φ ≫ f)) = _
  rw [← hi]
  exact specOverPointEquiv_postcomp (k := R) (Over.mk g) h φ

/-- An algebra map annihilating the original ideal descends through its actual affine
quotient by lifting global sections. -/
private def quotientLiftToDirectImage (I : Ideal A) {Z : Scheme.{u}} (g : Z ⟶ Spec R)
    (f : algebraSheaf R A ⟶ directImageStructure g)
    (h : idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map f = 0) :
    quotientSheaf R A I ⟶ directImageStructure g := by
  letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
  refine (directImageHomEquiv R (A ⧸ I) g).symm
    (Ideal.Quotient.liftₐ I (directImageHomEquiv R A g f) ?_)
  intro a ha
  rw [directImageHomEquiv_apply]
  exact ideal_kills_global R A I f h ⟨a,ha⟩

/-- The quotient lift recovers the given ambient map after the original quotient projection. -/
private theorem quotientLiftToDirectImage_projection (I : Ideal A)
    {Z : Scheme.{u}} (g : Z ⟶ Spec R)
    (f : algebraSheaf R A ⟶ directImageStructure g)
    (h : idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map f = 0) :
    quotientMap R A I ≫ quotientLiftToDirectImage R A I g f h = f := by
  letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
  apply (directImageHomEquiv R A g).injective
  rw [quotientMap, directImageHomEquiv_comp]
  unfold quotientLiftToDirectImage
  rw [Equiv.apply_symm_apply, Ideal.Quotient.liftₐ_comp]

/-- Maps from the affine quotient into a direct image are determined by their composites with
the original projection. -/
private theorem quotientMap_directImage_hom_ext (I : Ideal A)
    {Z : Scheme.{u}} (g : Z ⟶ Spec R)
    {f h : quotientSheaf R A I ⟶ directImageStructure g}
    (w : quotientMap R A I ≫ f = quotientMap R A I ≫ h) : f = h := by
  letI : Algebra R Γ(Z, ⊤) := globalSectionsAlgebra (k := R) (Over.mk g)
  apply (directImageHomEquiv R (A ⧸ I) g).injective
  apply Ideal.Quotient.algHom_ext
  have ww := congrArg (directImageHomEquiv R A g) w
  simpa only [quotientMap, directImageHomEquiv_comp] using ww

/-- Any actual map killing the original ideal factors through the actual
associated quotient algebra. Quasi-coherence supplies the B.7 target. -/
def quotientSheafDesc (I : Ideal A) {D : Under (Spec R).sheaf}
    (qc : IsQuasiCoherentSheafAlgebra D) (f : algebraSheaf R A ⟶ D)
    (h : idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map f = 0) :
    quotientSheaf R A I ⟶ D :=
  let Q := QuasiCoherentAlgebra.ofSheaf D qc
  let e := QuasiCoherentAlgebra.ofSheaf_algebraSheafIso D qc
  quotientLiftToDirectImage R A I Q.projection (f ≫ e.inv)
    (by rw [Functor.map_comp, ← Category.assoc, h, zero_comp]) ≫ e.hom

/-- The factorization preserves the original ambient algebra map. -/
theorem quotientSheafDesc_projection (I : Ideal A) {D : Under (Spec R).sheaf}
    (qc : IsQuasiCoherentSheafAlgebra D) (f : algebraSheaf R A ⟶ D)
    (h : idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map f = 0) :
    quotientMap R A I ≫ quotientSheafDesc R A I qc f h = f := by
  unfold quotientSheafDesc
  rw [← Category.assoc, quotientLiftToDirectImage_projection]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Quotient maps into a quasi-coherent actual algebra are determined
by their composite with the original ambient projection. -/
theorem quotientSheaf_hom_ext (I : Ideal A) {D : Under (Spec R).sheaf}
    (qc : IsQuasiCoherentSheafAlgebra D)
    {f h : quotientSheaf R A I ⟶ D}
    (w : quotientMap R A I ≫ f = quotientMap R A I ≫ h) : f = h := by
  let e := QuasiCoherentAlgebra.ofSheaf_algebraSheafIso D qc
  apply (cancel_mono e.inv).1
  exact quotientMap_directImage_hom_ext R A I
    (QuasiCoherentAlgebra.ofSheaf D qc).projection
    (by rw [← Category.assoc, ← Category.assoc, w])

section Source
variable (I : Ideal A) (E : (Spec R).Modules) (q : E ⟶ idealModule R A I)

/-- The actual coequalizer maps to the original affine quotient, killing
its complete source through its prescribed map to the ideal module. -/
def quotientComparison :
    ResidualAlgebra.quotient E (algebraSheaf R A) (q ≫ idealInclusion R A I) ⟶
      quotientSheaf R A I :=
  ResidualAlgebra.descend E (algebraSheaf R A) (q ≫ idealInclusion R A I)
    (quotientMap R A I) (by
      rw [Category.assoc, idealInclusion_quotientMap, comp_zero])

/-- The comparison from the source coequalizer preserves its original ambient quotient
projection. -/
private theorem quotientComparison_projection :
    ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I) ≫
        quotientComparison R A I E q = quotientMap R A I :=
  ResidualAlgebra.quotientπ_descend _ _ _ _ _

/-- An epimorphic map onto the original ideal transfers annihilation of the complete source
to the ideal inclusion. -/
private theorem quotientπ_kills_ideal [Epi q] :
    idealInclusion R A I ≫ (algebraUnderlyingFunctor (Spec R)).map
        (ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I)) = 0 :=
  (kills_comp_iff q (idealInclusion R A I) _).mp
    (ResidualAlgebra.quotientπ_kills E (algebraSheaf R A) (q ≫ idealInclusion R A I))

/-- The quotient by the complete original source is the actual algebra
associated to `A/I`. Epimorphicity of `q` identifies annihilation; no
injectivity or flatness of that source comparison is required. -/
def quotientIso [Epi q] (qc : IsQuasiCoherentModule E) :
    ResidualAlgebra.quotient E (algebraSheaf R A) (q ≫ idealInclusion R A I) ≅
      quotientSheaf R A I := by
  let C := algebraSheaf R A
  let i := q ≫ idealInclusion R A I
  let D := ResidualAlgebra.quotient E C i
  have qcD : IsQuasiCoherentSheafAlgebra D :=
    ResidualAlgebra.quotient_quasiCoherent E C i qc (algebraSheaf_quasiCoherent R A)
  let back := quotientSheafDesc R A I qcD
    (ResidualAlgebra.quotientπ E C i) (quotientπ_kills_ideal R A I E q)
  have hb : quotientMap R A I ≫ back = ResidualAlgebra.quotientπ E C i :=
    quotientSheafDesc_projection R A I qcD _ _
  have hf := quotientComparison_projection R A I E q
  refine
    { hom := quotientComparison R A I E q
      inv := back
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply ResidualAlgebra.quotient_hom_ext E C i
    rw [← Category.assoc, hf, hb, Category.comp_id]
  · apply quotientSheaf_hom_ext R A I (quotientSheaf_quasiCoherent R A I)
    rw [← Category.assoc, hb, hf, Category.comp_id]

/-- The comparison preserves the actual ambient quotient projection. -/
theorem quotientIso_projection [Epi q] (qc : IsQuasiCoherentModule E) :
    ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I) ≫
        (quotientIso R A I E q qc).hom = quotientMap R A I := by
  exact quotientComparison_projection R A I E q

end Source

/-- Evaluation on the whole base compares actual algebra sheaves with their global quotient
rings. -/
private def globalAlgebraSections (X : Scheme.{u}) : Under X.sheaf ⥤ CommRingCat.{u} :=
  Under.forget X.sheaf ⋙ sheafToPresheaf _ CommRingCat ⋙
    (evaluation X.Opensᵒᵖ CommRingCat).obj (op ⊤)

/-- The sheaf quotient projection reads the original ring quotient under the ΓSpec
identifications. -/
private theorem quotientMap_sections (I : Ideal A) :
    (quotientMap R A I).right.val.app (op ⊤) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        CommRingCat.ofHom (Ideal.Quotient.mk I) := by
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appLE ⊤ ⊤ _ ≫ _ = _
  have ht : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appLE ⊤ ⊤ (by simp) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop := by
    simp [Scheme.Hom.appLE]
  rw [ht]
  exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I))

variable (I : Ideal A) (E : (Spec R).Modules) (q : E ⟶ idealModule R A I) [Epi q]

/-- The actual global ring of the source quotient is the original ring
quotient `A/I`, via the constructed algebra-sheaf comparison. -/
def quotientSectionsIso (qc : IsQuasiCoherentModule E) :
    (ResidualAlgebra.quotient E (algebraSheaf R A) (q ≫ idealInclusion R A I)).right.val.obj (op ⊤) ≅
      CommRingCat.of (A ⧸ I) :=
  (globalAlgebraSections (Spec R)).mapIso (quotientIso R A I E q qc) ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))

/-- The global section comparison reads the original quotient map,
with the original affine section isomorphism on `A`. -/
theorem quotientSectionsIso_projection (qc : IsQuasiCoherentModule E) :
    (ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I)).right.val.app (op ⊤) ≫
        (quotientSectionsIso R A I E q qc).hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        CommRingCat.ofHom (Ideal.Quotient.mk I) := by
  change (globalAlgebraSections (Spec R)).map
    (ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I)) ≫
    ((globalAlgebraSections (Spec R)).map (quotientIso R A I E q qc).hom ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp, quotientIso_projection]
  exact quotientMap_sections R A I

/-- The original element `a` projects to its original class in `A/I`. -/
theorem quotientSectionsIso_projection_apply (qc : IsQuasiCoherentModule E) (a : A) :
    (quotientSectionsIso R A I E q qc).hom
      ((ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I)).right.val.app
        (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = Ideal.Quotient.mk I a := by
  have h := congrArg (fun f => f ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))
    (quotientSectionsIso_projection R A I E q qc)
  change (quotientSectionsIso R A I E q qc).hom
    ((ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I)).right.val.app
      (op ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
    Ideal.Quotient.mk I ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) at h
  rw [(Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_apply] at h
  exact h

end SHIGURE.SchemeDescent.ResidualAlgebraAffineImageQuotients
