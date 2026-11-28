import Formal.SHIGURE.Part2.Marked.SchemeCharts

/-! # The actual integer marking and its two local bases

Example 6.6 is realized by the original map `twoThreeMarking` on a nonzero
rank-one carrier with the empty primitive signature. The local coordinate
comparisons retain the original named columns and actual marked objects.

## Implementation notes

The coefficient model uses the ring itself, and the actual geometric model
is its associated sheaf. Thus basis normalization can be compared directly
with the original map rather than constructing unrelated fraction points.
-/

namespace SHIGURE.RealizationFamilies.Marked.Examples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent Opposite
open scoped TensorProduct

noncomputable section

/-- Coefficient extension of the original two named integer columns (Example 6.6). -/
def twoThreeCoefficientMarking (R : Type) [CommRing R] : (Fin 2 → R) →ₗ[R] R :=
  (twoThreeMarking (Pi.single 0 1) : ℤ) • LinearMap.proj 0 +
    (twoThreeMarking (Pi.single 1 1) : ℤ) • LinearMap.proj 1

/-- The coefficient extension retains precisely the original integer map. -/
theorem twoThreeCoefficientMarking_int : twoThreeCoefficientMarking ℤ = twoThreeMarking := by
  ext x
  simp [twoThreeCoefficientMarking, twoThreeMarking, Pi.single_apply]

/-- API for the original marking under coefficient extension. -/
theorem twoThreeCoefficientMarking_apply (R : Type) [CommRing R] (x : Fin 2 → R) :
    twoThreeCoefficientMarking R x = 2 * x 0 + 3 * x 1 := by
  simp [twoThreeCoefficientMarking, twoThreeMarking, zsmul_eq_mul]

/-- The same Bezout splitting proves surjectivity after every coefficient extension. -/
theorem twoThreeCoefficientMarking_surjective (R : Type) [CommRing R] :
    Function.Surjective (twoThreeCoefficientMarking R) := by
  intro x
  refine ⟨![(-x), x], ?_⟩
  rw [twoThreeCoefficientMarking_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The actual rank-one coefficient structure with no primitive operations. -/
def twoThreeCoefficientStructure (R : Type) [CommRing R] : TensorStructure R lineSignature where
  carrier _ := ModuleCat.of R R
  total e := nomatch e
  quantity e := nomatch e

/-- The actual coefficient structure has the prescribed rank and empty written Laws. -/
theorem twoThreeCoefficientStructure_property (R : Type) [CommRing R] :
    affineProperty (lineLaws ℤ) (fun _ => 1) (Int.castRingHom R)
      (twoThreeCoefficientStructure R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    change CoefficientDescent.FiniteLocallyFree R R
    exact CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
      ⟨inferInstance, inferInstance⟩
  · intro s p
    letI : Nontrivial R := p.nontrivial
    change Module.rankAtStalk R p = 1
    simp [Module.rankAtStalk_eq_finrank_of_free]
  · intro e; exact nomatch e
  · intro e; exact nomatch e


/-- Actual marked coefficient realization of the original pair after scalar extension. -/
def twoThreeAffine (R : Type) [CommRing R] :
    AffineMarkedRealization (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (Int.castRingHom R) :=
  ⟨⟨⟨twoThreeCoefficientStructure R, twoThreeCoefficientStructure_property R⟩,
    fun _ => twoThreeCoefficientMarking R⟩, fun _ => twoThreeCoefficientMarking_surjective R⟩

/-- The actual affine object uses the original linear map, with no renamed surrogate. -/
theorem twoThreeAffine_marking_int : (twoThreeAffine ℤ).val.marking PUnit.unit = twoThreeMarking :=
  twoThreeCoefficientMarking_int

/-- The canonical singleton free source identifies the selected-column domain with the unit sheaf. -/
def twoThreeRankOneFreeIso (X : Scheme) : freeModuleSheaf X 1 ≅ unitModule X :=
  coproductUniqueIso (fun _ : ULift (Fin 1) => unitModule X)

/-- The canonical singleton comparison sends its original generator to the identity. -/
theorem twoThreeRankOneFreeIso_ι (X : Scheme) (a : ULift (Fin 1)) :
    SheafOfModules.ιFree a ≫ (twoThreeRankOneFreeIso X).hom = 𝟙 _ := by
  exact (colimit.isColimit (Discrete.functor (fun _ : ULift (Fin 1) => unitModule X))).comp_coconePointUniqueUpToIso_hom
    (colimitCoconeOfUnique (fun _ : ULift (Fin 1) => unitModule X)).isColimit (Discrete.mk a)

/-- The actual marked scheme object of Example 6.6, on the unchanged unit carrier. -/
def twoThreeScheme (R : Type) [CommRing R] :
    SchemeMarkedRealization (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      (Spec.map (CommRingCat.ofHom (Int.castRingHom R))) := by
  let X := Spec (CommRingCat.of R)
  let A : SchemeTensorStructure X lineSignature :=
    { carrier := fun _ => unitModule X
      total := fun e => nomatch e
      quantity := fun e => nomatch e }
  have hA : schemeRealizationProperty (lineLaws ℤ) (fun _ => 1)
      (Spec.map (CommRingCat.ofHom (Int.castRingHom R))) A := by
    refine ⟨fun _ => (freeModuleSheaf_finiteLocallyFreeOfRank X 1).ofIso
      (twoThreeRankOneFreeIso X), ?_⟩
    intro U
    constructor <;> intro e <;> exact nomatch e
  let q : freeModuleSheaf X 2 ⟶ unitModule X := Sigma.desc
    (fun i : ULift (Fin 2) => (twoThreeMarking (Pi.single i.down 1)) • 𝟙 _)
  refine ⟨{ realization := ⟨A, hA⟩, marking := fun _ => q }, fun _ => ?_⟩
  have hq : (SheafOfModules.ιFree (⟨1⟩ : ULift (Fin 2)) -
      SheafOfModules.ιFree (⟨0⟩ : ULift (Fin 2))) ≫ q = 𝟙 _ := by
    have gen (j : Fin 2) : SheafOfModules.ιFree (⟨j⟩ : ULift (Fin 2)) ≫ q =
        twoThreeMarking (Pi.single j 1) • 𝟙 _ := Sigma.ι_desc _ _
    rw [Preadditive.sub_comp, gen, gen]
    have c0 : twoThreeMarking (Pi.single 0 1) = 2 := by norm_num [twoThreeMarking]
    have c1 : twoThreeMarking (Pi.single 1 1) = 3 := by norm_num [twoThreeMarking]
    rw [c0, c1]
    simp only [sub_eq_add_neg, ← sub_zsmul]
    norm_num
    rfl
  exact epi_of_epi_fac hq

/-- Select one of the two original named columns of the empty-operation signature. -/
def twoThreeColumn (j : Fin 2) :
    ChartIndex (sig := lineSignature) (fun _ => 2) (fun _ => 1) :=
  fun _ => ⟨⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩,
    by
      intro a b
      have h : a = b := Subsingleton.elim _ _
      subst b
      exact iff_of_true le_rfl le_rfl⟩

/-- The original coefficient in a chosen column. -/
def twoThreeColumnValue (j : Fin 2) : ℤ := twoThreeMarking (Pi.single j 1)

/-- The coefficient map evaluates each named column to its original integer value. -/
theorem twoThreeCoefficientMarking_single (R : Type) [CommRing R] (j : Fin 2) :
    twoThreeCoefficientMarking R (Pi.single j 1) = (twoThreeColumnValue j : R) := by
  fin_cases j <;> simp [twoThreeCoefficientMarking_apply, twoThreeColumnValue,
    twoThreeMarking]

/-- A unit original column gives an actual basis isomorphism on the unchanged carrier. -/
def twoThreeBasis (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) : Basis (Fin 1) R R :=
  (Basis.singleton (Fin 1) R).map (LinearEquiv.smulOfUnit (h.unit))

/-- The selected basis consists of precisely the original named column. -/
theorem twoThreeBasis_apply (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) (a : Fin 1) :
    twoThreeBasis R j h a = (twoThreeColumnValue j : R) := by
  simp [twoThreeBasis, Basis.map_apply, Basis.singleton_apply, LinearEquiv.smulOfUnit]

/-- Additive functors retain integral multiplication of the identity. -/
private theorem additive_map_zsmul_id {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (A : C) (n : ℤ) :
    F.map (n • 𝟙 A) = n • 𝟙 (F.obj A) := by
  rw [Functor.map_zsmul, F.map_id]

/-- Evaluation of integral multiplication on the actual unit sheaf uses the same section scalar. -/
private theorem unitModule_zsmul_id_apply (X : Scheme) (U : X.Opens) (n : ℤ) (r : Γ(X, U)) :
    (n • 𝟙 (unitModule X)).val.app (op U) r = n • r := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  letI : E.Additive := { map_add := by intro A B f g; rfl }
  exact congrArg (fun q : E.obj (unitModule X) ⟶ E.obj (unitModule X) => q r)
    (additive_map_zsmul_id E (unitModule X) n)

/-- Each original named sheaf generator is multiplication by its original integer coefficient. -/
theorem twoThreeScheme_generator (R : Type) [CommRing R] (j : Fin 2) :
    SheafOfModules.ιFree (R := (Spec (CommRingCat.of R)).ringCatSheaf)
        (⟨j⟩ : ULift (Fin 2)) ≫ (twoThreeScheme R).obj.marking PUnit.unit =
      twoThreeColumnValue j • 𝟙 (unitModule (Spec (CommRingCat.of R))) := by
  exact Sigma.ι_desc _ (⟨j⟩ : ULift (Fin 2))

/-- The canonical actual pullback of the unit carrier compares the two original marked objects. -/
def twoThreeSchemePullbackCarrierIso {R S : Type} [CommRing R] [CommRing S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback f).obj ((twoThreeScheme R).obj.realization.obj.carrier PUnit.unit) ≅
      (twoThreeScheme S).obj.realization.obj.carrier PUnit.unit :=
  unitModulePullbackIso f

/-- Canonical free-source pullback preserves markings whose named coefficients are integral scalars. -/
private theorem free_pullback_scalar_marking {X Y : Scheme} (f : Y ⟶ X)
    (qX : freeModuleSheaf X 2 ⟶ unitModule X)
    (qY : freeModuleSheaf Y 2 ⟶ unitModule Y) (c : Fin 2 → ℤ)
    (hX : ∀ j, SheafOfModules.ιFree (⟨j⟩ : ULift (Fin 2)) ≫ qX = c j • 𝟙 _)
    (hY : ∀ j, SheafOfModules.ιFree (⟨j⟩ : ULift (Fin 2)) ≫ qY = c j • 𝟙 _) :
    (SchemeDescent.freeModuleSheafPullbackIso f 2).inv ≫
      (Scheme.Modules.pullback f).map qX ≫ (unitModulePullbackIso f).hom = qY := by
  apply (cancel_epi (SchemeDescent.freeModuleSheafPullbackIso f 2).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback f) _ _
      (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift (Fin 2))))
  rintro ⟨j⟩
  change (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (⟨j⟩ : ULift (Fin 2))) ≫ _ =
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (⟨j⟩ : ULift (Fin 2))) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, hX,
    additive_map_zsmul_id, Preadditive.zsmul_comp, Category.id_comp,
    ← Category.assoc, freeModuleSheafPullbackIso_ιFree, Category.assoc, hY,
    Preadditive.comp_zsmul, Category.comp_id]
  rfl

/-- The canonical comparison of geometric pullback preserves every original named generator. -/
theorem twoThreeSchemePullbackCarrierIso_marking {R S : Type} [CommRing R] [CommRing S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    (SchemeDescent.freeModuleSheafPullbackIso f 2).inv ≫
      (Scheme.Modules.pullback f).map ((twoThreeScheme R).obj.marking PUnit.unit) ≫
        (twoThreeSchemePullbackCarrierIso f).hom =
      (twoThreeScheme S).obj.marking PUnit.unit :=
  free_pullback_scalar_marking f _ _ twoThreeColumnValue
    (twoThreeScheme_generator R) (twoThreeScheme_generator S)

/-- The original object pulled along a spectrum map, with only its base proof transported. -/
def twoThreeSchemePullbackIso {R S : Type} [CommRing R] [CommRing S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (h : f ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom R)) =
      Spec.map (CommRingCat.ofHom (Int.castRingHom S))) :
    (schemeMarkedBaseCongr (lineLaws ℤ) (fun _ => 2) (fun _ => 1) h).functor.obj
      ((schemeMarkedPullback (lineLaws ℤ) (fun _ => 2) (fun _ => 1) f
        (Spec.map (CommRingCat.ofHom (Int.castRingHom R)))).obj (twoThreeScheme R)) ≅
      twoThreeScheme S := by
  let A := (schemeMarkedBaseCongr (lineLaws ℤ) (fun _ => 2) (fun _ => 1) h).functor.obj
    ((schemeMarkedPullback (lineLaws ℤ) (fun _ => 2) (fun _ => 1) f
      (Spec.map (CommRingCat.ofHom (Int.castRingHom R)))).obj (twoThreeScheme R))
  refine schemeMarkedIsoMk (lineLaws ℤ) (fun _ => 2) (fun _ => 1) A (twoThreeScheme S)
    (SchemeTensorStructure.isoOfCarrierIso (A := A.obj.realization.obj)
      (B := (twoThreeScheme S).obj.realization.obj)
      (fun _ => twoThreeSchemePullbackCarrierIso f)
      (fun e => nomatch e) (fun e => nomatch e)) ?_
  intro s
  cases s
  exact twoThreeSchemePullbackCarrierIso_marking f

/-- The actual selected sheaf morphism is multiplication by its original coefficient. -/
theorem twoThreeScheme_selected (R : Type) [CommRing R] (j : Fin 2) :
    selectedGeneratorMap (fun _ => 2) (fun _ => 1) (twoThreeColumn j) PUnit.unit ≫
      (twoThreeScheme R).obj.marking PUnit.unit =
    (twoThreeRankOneFreeIso (Spec (CommRingCat.of R))).hom ≫
      (twoThreeColumnValue j • 𝟙 (unitModule (Spec (CommRingCat.of R)))) := by
  apply (SheafOfModules.isColimitFreeCofan
    (R := (Spec (CommRingCat.of R)).ringCatSheaf) (ULift (Fin 1))).hom_ext
  rintro ⟨a⟩
  change SheafOfModules.ιFree (a : ULift (Fin 1)) ≫ _ =
    SheafOfModules.ιFree (a : ULift (Fin 1)) ≫ _
  rw [← Category.assoc]
  change (SheafOfModules.ιFree (a : ULift (Fin 1)) ≫
    SheafOfModules.freeMap (fun _ : ULift (Fin 1) => (⟨j⟩ : ULift (Fin 2)))) ≫ _ = _
  rw [SheafOfModules.ιFree_freeMap, twoThreeScheme_generator,
    ← Category.assoc, twoThreeRankOneFreeIso_ι, Category.id_comp]

/-- Integral scalar multiplication on the unit sheaf is invertible when its coefficient is a unit. -/
private theorem unitModule_zsmul_id_isIso (R : Type) [CommRing R] (n : ℤ)
    (h : IsUnit (n : R)) : IsIso (n • 𝟙 (unitModule (Spec (CommRingCat.of R)))) := by
  let f : ModuleCat.of R R ⟶ ModuleCat.of R R := n • 𝟙 _
  have hf : f = (LinearEquiv.smulOfUnit (M := R) h.unit).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change n • r = h.unit • r
    simp [Units.smul_def, zsmul_eq_mul]
  letI : IsIso f := hf ▸ (LinearEquiv.smulOfUnit (M := R) h.unit).toModuleIso.isIso_hom
  have hi : IsIso ((tilde.functor (CommRingCat.of R)).map f) := inferInstance
  letI : (tilde.functor (CommRingCat.of R)).Additive :=
    { map_add := by intro A B f g; exact tilde.map_add f g }
  have image : (tilde.functor (CommRingCat.of R)).map f =
      n • 𝟙 (unitModule (Spec (CommRingCat.of R))) :=
    additive_map_zsmul_id (tilde.functor (CommRingCat.of R)) (ModuleCat.of R R) n
  exact image ▸ hi

/-- A unit selected original coefficient is a basis of the actual marked unit sheaf. -/
theorem twoThreeScheme_hasBasisColumns (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :
    hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j)
      (twoThreeScheme R) := by
  intro s
  cases s
  rw [twoThreeScheme_selected]
  letI := unitModule_zsmul_id_isIso R (twoThreeColumnValue j) h
  infer_instance

/-- An actual global basis column on the integer object would force its original integer coefficient to be a unit. -/
theorem twoThreeScheme_isUnit_of_hasBasisColumns (j : Fin 2)
    (h : hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j)
      (twoThreeScheme ℤ)) : IsUnit (twoThreeColumnValue j) := by
  have hi := h PUnit.unit
  rw [twoThreeScheme_selected] at hi
  letI := hi
  letI : IsIso (twoThreeColumnValue j • 𝟙 (unitModule (Spec (CommRingCat.of ℤ)))) :=
    IsIso.of_isIso_comp_left (twoThreeRankOneFreeIso (Spec (CommRingCat.of ℤ))).hom _
  let E := SheafOfModules.evaluation (Spec (CommRingCat.of ℤ)).ringCatSheaf (op ⊤)
  let e := (E.mapIso (asIso
    (twoThreeColumnValue j • 𝟙 (unitModule (Spec (CommRingCat.of ℤ)))))).toLinearEquiv
  obtain ⟨x, hx⟩ := e.surjective (1 : Γ(Spec (CommRingCat.of ℤ), ⊤))
  have hx' : twoThreeColumnValue j • x = (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)) := by
    have eval := unitModule_zsmul_id_apply (Spec (CommRingCat.of ℤ)) ⊤ (twoThreeColumnValue j) x
    exact eval.symm.trans hx
  have value : (twoThreeColumnValue j : ℤ) *
      (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom x = 1 := by
    have eq := congrArg (fun r => (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom r) hx'
    change (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom (twoThreeColumnValue j • x) = _ at eq
    simpa only [map_zsmul, zsmul_eq_mul, map_one] using eq
  exact IsUnit.of_mul_eq_one _ value

/-- Neither original named column is a global basis of this same actual marked object. -/
theorem twoThreeScheme_not_hasBasisColumns (j : Fin 2) :
    ¬ hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j)
      (twoThreeScheme ℤ) := by
  intro h
  have hu := twoThreeScheme_isUnit_of_hasBasisColumns j h
  fin_cases j <;> norm_num [twoThreeColumnValue, twoThreeMarking, Pi.single_apply,
    Int.isUnit_iff] at hu

/-- The first localized original column is a unit on the actual D(2) coefficient spectrum. -/
theorem twoThreeColumnValue_two_isUnit :
    IsUnit (twoThreeColumnValue 0 : Localization.Away (2 : ℤ)) := by
  have c : twoThreeColumnValue 0 = 2 := by norm_num [twoThreeColumnValue, twoThreeMarking]
  rw [c]
  simpa only [map_ofNat, Int.cast_ofNat] using
    (IsLocalization.Away.algebraMap_isUnit (2 : ℤ) :
      IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) 2))

/-- The second localized original column is a unit on the actual D(3) coefficient spectrum. -/
theorem twoThreeColumnValue_three_isUnit :
    IsUnit (twoThreeColumnValue 1 : Localization.Away (3 : ℤ)) := by
  have c : twoThreeColumnValue 1 = 3 := by norm_num [twoThreeColumnValue, twoThreeMarking]
  rw [c]
  simpa only [map_ofNat, Int.cast_ofNat] using
    (IsLocalization.Away.algebraMap_isUnit (3 : ℤ) :
      IsUnit (algebraMap ℤ (Localization.Away (3 : ℤ)) 3))

/-- The local basis coordinate is calculated from the original actual coefficient marking. -/
theorem twoThreeBasis_coordinates (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) (x : Fin 2 → R) :
    (twoThreeBasis R j h).equivFun (twoThreeCoefficientMarking R x) 0 =
      (↑(h.unit⁻¹) : R) * (2 * x 0 + 3 * x 1) := by
  simp [twoThreeBasis, Basis.map_equivFun, Basis.equivFun_apply,
    Basis.singleton_repr, LinearEquiv.smulOfUnit, twoThreeCoefficientMarking_apply,
    Units.smul_def, smul_eq_mul, mul_add]

/-- Actual affine sections read the same two original integer columns, on every open. -/
theorem twoThreeScheme_sections_marking (R : Type) [CommRing R]
    (U : (Spec (CommRingCat.of R)).affineOpens) :
    (schemeMarkedAffineSections (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      (twoThreeScheme R) U).val.marking PUnit.unit = twoThreeCoefficientMarking Γ(Spec (CommRingCat.of R), U.1) := by
  apply (Pi.basisFun Γ(Spec (CommRingCat.of R), U.1) (Fin 2)).ext
  intro j
  rw [Pi.basisFun_apply]
  change ((twoThreeScheme R).obj.marking PUnit.unit).val.app (op U.1)
    ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of R)) U.1 2).symm
      (Pi.single j 1)) = twoThreeCoefficientMarking Γ(Spec (CommRingCat.of R), U.1) (Pi.single j 1)
  rw [twoThreeCoefficientMarking_single]
  have source : (SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of R)) U.1 2).symm
      (Pi.single j 1) =
      (SheafOfModules.ιFree (R := (Spec (CommRingCat.of R)).ringCatSheaf)
        (⟨j⟩ : ULift (Fin 2))).val.app (op U.1) (1 : Γ(Spec (CommRingCat.of R), U.1)) := by
    apply (SchemeDescent.freeModuleSheafSectionsEquiv (Spec (CommRingCat.of R)) U.1 2).injective
    rw [LinearEquiv.apply_symm_apply, SchemeDescent.freeModuleSheafSectionsEquiv_ιFree]
  rw [source]
  have value := congrArg (fun q => q.val.app (op U.1) (1 : Γ(Spec (CommRingCat.of R), U.1)))
    (twoThreeScheme_generator R j)
  change ((twoThreeScheme R).obj.marking PUnit.unit).val.app (op U.1)
    ((SheafOfModules.ιFree (R := (Spec (CommRingCat.of R)).ringCatSheaf)
      (⟨j⟩ : ULift (Fin 2))).val.app (op U.1) (1 : Γ(Spec (CommRingCat.of R), U.1))) =
    (twoThreeColumnValue j • 𝟙 (unitModule (Spec (CommRingCat.of R)))).val.app (op U.1)
      (1 : Γ(Spec (CommRingCat.of R), U.1)) at value
  exact value.trans ((unitModule_zsmul_id_apply (Spec (CommRingCat.of R)) U.1
    (twoThreeColumnValue j) 1).trans (by simp only [zsmul_eq_mul, mul_one]))

/-- Original-ring coefficient recovery of the actual integer sheaf object is the original map. -/
theorem twoThreeScheme_coefficient_readout (x : Fin 2 → ℤ) :
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
      ((schemeMarkedCoefficientSectionsIso (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (Int.castRingHom ℤ) (twoThreeScheme ℤ) PUnit.unit).hom
          ((schemeMarkedCoefficients (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
            (Int.castRingHom ℤ) (twoThreeScheme ℤ)).val.marking PUnit.unit x)) =
      twoThreeMarking x := by
  rw [schemeMarkedCoefficients_sections_marking]
  have sections := twoThreeScheme_sections_marking ℤ ⟨⊤, isAffineOpen_top _⟩
  have value := LinearMap.congr_fun sections (fun a => (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv (x a))
  change _ = twoThreeCoefficientMarking Γ(Spec (CommRingCat.of ℤ), ⊤) _ at value
  change (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
    ((schemeMarkedAffineSections (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      (twoThreeScheme ℤ) ⟨⊤, isAffineOpen_top _⟩).val.marking PUnit.unit _) = _
  rw [value, twoThreeCoefficientMarking_apply]
  change _ = 2 * x 0 + 3 * x 1
  simp only [map_add, map_mul, map_ofNat, Iso.inv_hom_id_apply]

/-- The actual selected section basis is the original coefficient basis on the same unit carrier. -/
theorem twoThreeScheme_selectedSectionBasis (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R))
    (U : (Spec (CommRingCat.of R)).affineOpens)
    (hU : IsUnit (twoThreeColumnValue j : Γ(Spec (CommRingCat.of R), U.1))) :
    schemeSelectedSectionBasis (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)
      (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h) U PUnit.unit =
      twoThreeBasis Γ(Spec (CommRingCat.of R), U.1) j hU := by
  apply DFunLike.ext
  intro a
  rw [← schemeSelectedSectionBasis_marking]
  change (schemeMarkedAffineSections (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
    (twoThreeScheme R) U).val.marking PUnit.unit (Pi.single j 1) = _
  rw [twoThreeScheme_sections_marking]
  change twoThreeCoefficientMarking Γ(Spec (CommRingCat.of R), U.1) (Pi.single j 1) =
    twoThreeBasis Γ(Spec (CommRingCat.of R), U.1) j hU a
  exact (twoThreeCoefficientMarking_single Γ(Spec (CommRingCat.of R), U.1) j).trans
    (twoThreeBasis_apply Γ(Spec (CommRingCat.of R), U.1) j hU a).symm

/-- Every coefficient homomorphism preserves the fixed integer base of the actual objects. -/
theorem twoThreeSpec_base {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom R)) =
      Spec.map (CommRingCat.ofHom (Int.castRingHom S)) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext n
  simp

/-- The actual localization spectrum map used for the D(a) pullback. -/
def twoThreeLocalizationMap (a : ℤ) :
    Spec (CommRingCat.of (Localization.Away a)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away a)))

/-- The localization spectrum is the actual basic open D(a), retaining its scheme map. -/
theorem twoThreeLocalizationMap_range (a : ℤ) :
    Set.range (twoThreeLocalizationMap a).base = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum ℤ)) := by
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away a) a

/-- The two actual local domains cover the original integer spectrum. -/
theorem twoThreeLocalizationMap_cover :
    Set.range (twoThreeLocalizationMap 2).base ∪ Set.range (twoThreeLocalizationMap 3).base = Set.univ := by
  rw [twoThreeLocalizationMap_range, twoThreeLocalizationMap_range]
  exact congrArg (fun U : TopologicalSpace.Opens (PrimeSpectrum ℤ) => (U : Set (PrimeSpectrum ℤ)))
    twoThreeMarking_open_cover

/-- The actual D(a) object is canonically the pullback of the original integer marked object. -/
def twoThreeLocalizationMarkedIso (a : ℤ) :=
  twoThreeSchemePullbackIso (twoThreeLocalizationMap a)
    (twoThreeSpec_base (algebraMap ℤ (Localization.Away a)))

/-- The first original column is an actual sheaf basis on D(2). -/
theorem twoThreeLocalTwo_hasBasisColumns :
    hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn 0)
      (twoThreeScheme (Localization.Away (2 : ℤ))) :=
  twoThreeScheme_hasBasisColumns _ 0 twoThreeColumnValue_two_isUnit

/-- The second original column is an actual sheaf basis on D(3). -/
theorem twoThreeLocalThree_hasBasisColumns :
    hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn 1)
      (twoThreeScheme (Localization.Away (3 : ℤ))) :=
  twoThreeScheme_hasBasisColumns _ 1 twoThreeColumnValue_three_isUnit

/-- The actual selected-basis classifier of the same marked coefficient object. -/
def twoThreeChartPoint (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :=
  schemeSelectedChartOverPoint (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)
    (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h)

/-- Include the actual selected-basis point into the original glued representing scheme. -/
def twoThreeGluedChartPoint (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :
    Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom R))) ⟶
      Over.mk (markedSchemeBase (lineLaws ℤ) (fun _ => 2) (fun _ => 1)) :=
  twoThreeChartPoint R j h ≫ Over.homMk
    (chartInclusion (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j))
    (chartInclusion_base (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j))

/-- The classifier point recovers the original marked object by the actual universal pullback. -/
theorem twoThreeGluedChartPoint_class (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :
    markedSchemePointEquiv (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _
      (twoThreeGluedChartPoint R j h) =
      markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R) := by
  exact (universalMarked_chartPointClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
    (twoThreeColumn j) _ _ (twoThreeChartPoint R j h)).trans
      (chartPointObject_classify_markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn j) (twoThreeScheme R) (twoThreeScheme_hasBasisColumns R j h))

/-- The global classifier point attached to the same original actual marked object. -/
def twoThreeGlobalPoint (R : Type) [CommRing R] :
    Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom R))) ⟶
      Over.mk (markedSchemeBase (lineLaws ℤ) (fun _ => 2) (fun _ => 1)) :=
  (markedSchemePointEquiv (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _).symm
    (markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R))

/-- The global class recovered by the actual universal object is precisely the original marking. -/
theorem twoThreeGlobalPoint_class (R : Type) [CommRing R] :
    markedSchemePointEquiv (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _
      (twoThreeGlobalPoint R) = markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R) :=
  (markedSchemePointEquiv (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _).apply_symm_apply _

/-- Every actual local basis classifier is the same global-class point of its local object. -/
theorem twoThreeGluedChartPoint_eq_global (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :
    twoThreeGluedChartPoint R j h = twoThreeGlobalPoint R := by
  apply (markedSchemePointEquiv (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _).injective
  rw [twoThreeGluedChartPoint_class, twoThreeGlobalPoint_class]

/-- The original unit column remains a unit under the canonical actual global-section map. -/
theorem twoThreeTopColumn_isUnit (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :
    IsUnit (twoThreeColumnValue j : Γ(Spec (CommRingCat.of R), ⊤)) := by
  simpa only [map_intCast] using h.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- The actual original-marking matrix in its selected sheaf basis, read over the original ring. -/
def twoThreeNormalizedReadout (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) (x : Fin 2 → R) : R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((schemeSelectedSectionChartData (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)
      (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h) ⟨⊤, isAffineOpen_top _⟩).val.marking
        PUnit.unit (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a)) 0)

/-- The selected sheaf coordinates satisfy the original coefficient-change equation. -/
theorem twoThreeNormalizedReadout_mul (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) (x : Fin 2 → R) :
    (twoThreeColumnValue j : R) * twoThreeNormalizedReadout R j h x =
      twoThreeCoefficientMarking R x := by
  let U : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let G := Γ(Spec (CommRingCat.of R), ⊤)
  let hg := twoThreeTopColumn_isUnit R j h
  let y : Fin 2 → G := fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv (x a)
  have coords :
      (schemeSelectedSectionChartData (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)
        (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h) U).val.marking PUnit.unit y 0 =
        (↑hg.unit⁻¹ : G) * twoThreeCoefficientMarking G y := by
    change (schemeSelectedSectionBasis (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      (twoThreeScheme R) (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h) U PUnit.unit).equivFun
        ((schemeMarkedAffineSections (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
          (twoThreeScheme R) U).val.marking PUnit.unit y) 0 = _
    rw [twoThreeScheme_selectedSectionBasis R j h U hg, twoThreeScheme_sections_marking]
    exact (twoThreeBasis_coordinates G j hg y).trans
      (congrArg (fun z => (↑hg.unit⁻¹ : G) * z) (twoThreeCoefficientMarking_apply G y).symm)
  have product : (twoThreeColumnValue j : G) *
      ((↑hg.unit⁻¹ : G) * twoThreeCoefficientMarking G y) = twoThreeCoefficientMarking G y := by
    have inv : (twoThreeColumnValue j : G) * (↑hg.unit⁻¹ : G) = 1 := by
      exact (congrArg (fun c : G => c * (↑hg.unit⁻¹ : G)) hg.unit_spec).symm.trans hg.unit.mul_inv
    rw [← mul_assoc, inv, one_mul]
  have mapped := congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of R)).hom z) product
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((twoThreeColumnValue j : G) * ((↑hg.unit⁻¹ : G) * twoThreeCoefficientMarking G y)) = _ at mapped
  rw [map_mul, map_intCast, ← coords] at mapped
  change _ * twoThreeNormalizedReadout R j h x = _ at mapped
  exact mapped.trans (by simp [twoThreeCoefficientMarking_apply, y, map_ofNat])

/-- The actual quotient-chart point recovers the selected-basis data used by the matrix readout. -/
theorem twoThreeSelectedChartPoint_recovered (R : Type) [CommRing R] (j : Fin 2)
    (h : IsUnit (twoThreeColumnValue j : R)) :
    let U : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    letI : Algebra ℤ Γ(Spec (CommRingCat.of R), ⊤) :=
      (sectionBaseMap (Spec.map (CommRingCat.ofHom (Int.castRingHom R))) ⊤).toAlgebra
    realizationOfChartHom ℤ (twoThreeColumn j) (lineLaws ℤ)
      (schemeSelectedSectionChartPoint (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)
        (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h) U) =
      schemeSelectedSectionChartData (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)
        (twoThreeColumn j) (twoThreeScheme_hasBasisColumns R j h) U :=
  by
    dsimp only
    letI : Algebra ℤ Γ(Spec (CommRingCat.of R), ⊤) :=
      (sectionBaseMap (Spec.map (CommRingCat.ofHom (Int.castRingHom R))) ⊤).toAlgebra
    exact (chartPointEquiv _ _ _).apply_symm_apply _

/-- The actual D(2) classifier matrix is exactly `(1,3/2)` for the original marking. -/
theorem twoThreeLocalTwo_normalized :
    (fun a => twoThreeNormalizedReadout (Localization.Away (2 : ℤ)) 0
      twoThreeColumnValue_two_isUnit (Pi.single a 1)) = ![1, threeOverTwo] := by
  funext a
  apply twoThreeColumnValue_two_isUnit.mul_left_cancel
  rw [twoThreeNormalizedReadout_mul, twoThreeCoefficientMarking_single]
  fin_cases a
  · norm_num [twoThreeColumnValue, twoThreeMarking]
  · have inv := IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
    have c0 : twoThreeColumnValue 0 = 2 := by norm_num [twoThreeColumnValue, twoThreeMarking]
    have c1 : twoThreeColumnValue 1 = 3 := by norm_num [twoThreeColumnValue, twoThreeMarking]
    simp only [c0, threeOverTwo, map_ofNat, Int.cast_ofNat]
    calc
      (3 : Localization.Away (2 : ℤ)) = 3 * (2 * IsLocalization.Away.invSelf (2 : ℤ)) := by
        have hi : (2 : Localization.Away (2 : ℤ)) * IsLocalization.Away.invSelf (2 : ℤ) = 1 := by
          simpa only [map_ofNat] using inv
        calc
          _ = 3 * (1 : Localization.Away (2 : ℤ)) := by ring
          _ = _ := congrArg (fun z : Localization.Away (2 : ℤ) => 3 * z) hi.symm
      _ = 2 * (3 * IsLocalization.Away.invSelf (2 : ℤ)) := by ring

/-- The actual D(3) classifier matrix is exactly `(2/3,1)` for the original marking. -/
theorem twoThreeLocalThree_normalized :
    (fun a => twoThreeNormalizedReadout (Localization.Away (3 : ℤ)) 1
      twoThreeColumnValue_three_isUnit (Pi.single a 1)) = ![twoOverThree, 1] := by
  funext a
  apply twoThreeColumnValue_three_isUnit.mul_left_cancel
  rw [twoThreeNormalizedReadout_mul, twoThreeCoefficientMarking_single]
  fin_cases a
  · have inv := IsLocalization.Away.mul_invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)
    have c0 : twoThreeColumnValue 0 = 2 := by norm_num [twoThreeColumnValue, twoThreeMarking]
    have c1 : twoThreeColumnValue 1 = 3 := by norm_num [twoThreeColumnValue, twoThreeMarking]
    simp only [c1, twoOverThree, map_ofNat, Int.cast_ofNat]
    calc
      (2 : Localization.Away (3 : ℤ)) = 2 * (3 * IsLocalization.Away.invSelf (3 : ℤ)) := by
        have hi : (3 : Localization.Away (3 : ℤ)) * IsLocalization.Away.invSelf (3 : ℤ) = 1 := by
          simpa only [map_ofNat] using inv
        calc
          _ = 2 * (1 : Localization.Away (3 : ℤ)) := by ring
          _ = _ := congrArg (fun z : Localization.Away (3 : ℤ) => 2 * z) hi.symm
      _ = 3 * (2 * IsLocalization.Away.invSelf (3 : ℤ)) := by ring
  · norm_num [twoThreeColumnValue, twoThreeMarking]

/-- Relative pullback computes an original marked class through its actual marked isomorphism. -/
private theorem relative_markClass_of_iso {k : Type} [CommRing k]
    {sig : Signature} (P : AffineLawPresentation k sig)
    (generators rank : sig.SortType → ℕ) {X Y : Scheme}
    {b : X ⟶ Spec (CommRingCat.of k)} {c : Y ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (B : SchemeMarkedRealization P generators rank c) (a : Over.mk c ⟶ Over.mk b)
    (e : (schemeMarkedBaseCongr P generators rank (Over.w a)).functor.obj
      ((schemeMarkedPullback P generators rank a.left b).obj A) ≅ B) :
    relativeMarkPullback P generators rank (markClass P generators rank A) a =
      markClass P generators rank B := by
  change markBaseCongr P generators rank (Over.w a)
    (markPullback P generators rank a.left b (markClass P generators rank A)) = _
  rw [markClass_pullback]
  change markBaseCongr _ _ _ _ ((equivShrink _).toFun (Quotient.mk _ _)) = _
  rw [markBaseCongr_mk]
  exact (markClass_eq_iff P generators rank _ _).mpr ⟨e⟩

/-- The original marked class commutes with arbitrary coefficient pullback via the actual marked isomorphism. -/
theorem twoThreeScheme_class_pullback {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    relativeMarkPullback (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      (markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R))
      (Over.homMk (Spec.map (CommRingCat.ofHom f)) (twoThreeSpec_base f)) =
      markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme S) :=
  relative_markClass_of_iso (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
    (twoThreeScheme R) (twoThreeScheme S)
    (Over.homMk (Spec.map (CommRingCat.ofHom f)) (twoThreeSpec_base f))
    (twoThreeSchemePullbackIso (Spec.map (CommRingCat.ofHom f)) (twoThreeSpec_base f))

/-- Relative naturality of the existing representing bijection, before specialization to concrete gluing data. -/
private theorem markedPoint_relative_natural {k : Type} [CommRing k]
    {sig : Signature} [Finite sig.SortType] (P : AffineLawPresentation k sig)
    (generators rank : sig.SortType → ℕ) {X Y : Scheme}
    {b : X ⟶ Spec (CommRingCat.of k)} {c : Y ⟶ Spec (CommRingCat.of k)}
    (a : Over.mk c ⟶ Over.mk b)
    (f : Over.mk b ⟶ Over.mk (markedSchemeBase P generators rank)) :
    markedSchemePointEquiv P generators rank Y c (a ≫ f) =
      relativeMarkPullback P generators rank
        (markedSchemePointEquiv P generators rank X b f) a :=
  relativeMarkPullback_comp P generators rank
    (markClass P generators rank (universalMarked P generators rank)) a f

/-- The global classifier is natural for these same original coefficient objects. -/
theorem twoThreeGlobalPoint_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (Over.homMk (Spec.map (CommRingCat.ofHom f)) (twoThreeSpec_base f)) ≫ twoThreeGlobalPoint R =
      twoThreeGlobalPoint S := by
  apply (markedSchemePointEquiv (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _).injective
  rw [markedPoint_relative_natural, twoThreeGlobalPoint_class,
    twoThreeScheme_class_pullback, twoThreeGlobalPoint_class]

/-- Each localized basis chart is the restriction of the original integer global classifier. -/
theorem twoThreeGlobalPoint_localizations :
    (Over.homMk (twoThreeLocalizationMap 2)
      (twoThreeSpec_base (algebraMap ℤ (Localization.Away (2 : ℤ))))) ≫ twoThreeGlobalPoint ℤ =
        twoThreeGluedChartPoint (Localization.Away (2 : ℤ)) 0 twoThreeColumnValue_two_isUnit ∧
    (Over.homMk (twoThreeLocalizationMap 3)
      (twoThreeSpec_base (algebraMap ℤ (Localization.Away (3 : ℤ))))) ≫ twoThreeGlobalPoint ℤ =
        twoThreeGluedChartPoint (Localization.Away (3 : ℤ)) 1 twoThreeColumnValue_three_isUnit := by
  constructor
  · rw [twoThreeGluedChartPoint_eq_global]
    exact twoThreeGlobalPoint_natural _
  · rw [twoThreeGluedChartPoint_eq_global]
    exact twoThreeGlobalPoint_natural _

/-- Both original columns become units on the genuine overlap spectrum D(6). -/
theorem twoThreeOverlapColumn_isUnit (j : Fin 2) :
    IsUnit (twoThreeColumnValue j : Localization.Away (6 : ℤ)) := by
  fin_cases j
  · have hu := IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (6 : ℤ))
      (6 : ℤ) (show (2 : ℤ) ∣ 6 by norm_num)
    simpa [twoThreeColumnValue, twoThreeMarking] using hu
  · have hu := IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (6 : ℤ))
      (6 : ℤ) (show (3 : ℤ) ∣ 6 by norm_num)
    simpa [twoThreeColumnValue, twoThreeMarking] using hu

/-- The first local ring restricts to the same actual D(6) coefficient ring. -/
def twoThreeOverlapTwoRingHom : Localization.Away (2 : ℤ) →+* Localization.Away (6 : ℤ) :=
  IsLocalization.Away.lift (2 : ℤ)
    (IsLocalization.Away.isUnit_of_dvd (6 : ℤ) (by norm_num))

/-- The second local ring restricts to the same actual D(6) coefficient ring. -/
def twoThreeOverlapThreeRingHom : Localization.Away (3 : ℤ) →+* Localization.Away (6 : ℤ) :=
  IsLocalization.Away.lift (3 : ℤ)
    (IsLocalization.Away.isUnit_of_dvd (6 : ℤ) (by norm_num))

/-- The two local classifier points agree on the overlap and both recover the same original global class. -/
theorem twoThreeLocalPoints_overlap :
    (Over.homMk (Spec.map (CommRingCat.ofHom twoThreeOverlapTwoRingHom))
      (twoThreeSpec_base twoThreeOverlapTwoRingHom) :
      Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (Localization.Away (6 : ℤ))))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (Localization.Away (2 : ℤ)))))) ≫
        twoThreeGluedChartPoint (Localization.Away (2 : ℤ)) 0 twoThreeColumnValue_two_isUnit =
    (Over.homMk (Spec.map (CommRingCat.ofHom twoThreeOverlapThreeRingHom))
      (twoThreeSpec_base twoThreeOverlapThreeRingHom) :
      Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (Localization.Away (6 : ℤ))))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom (Localization.Away (3 : ℤ)))))) ≫
        twoThreeGluedChartPoint (Localization.Away (3 : ℤ)) 1 twoThreeColumnValue_three_isUnit := by
  rw [twoThreeGluedChartPoint_eq_global, twoThreeGluedChartPoint_eq_global,
    twoThreeGlobalPoint_natural, twoThreeGlobalPoint_natural]

/-- The actual chart morphism itself commutes with coefficient pullback, as detected by the original open immersion. -/
theorem twoThreeChartPoint_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j : Fin 2) (hR : IsUnit (twoThreeColumnValue j : R))
    (hS : IsUnit (twoThreeColumnValue j : S)) :
    Spec.map (CommRingCat.ofHom f) ≫ (twoThreeChartPoint R j hR).left =
      (twoThreeChartPoint S j hS).left := by
  letI : IsOpenImmersion (chartInclusion (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      (twoThreeColumn j)) :=
    Scheme.GlueData.ι_isOpenImmersion (markedGlueData (lineLaws ℤ) (fun _ => 2) (fun _ => 1)) _
  apply (cancel_mono (chartInclusion (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
    (twoThreeColumn j))).mp
  have eq := twoThreeGlobalPoint_natural f
  rw [← twoThreeGluedChartPoint_eq_global R j hR,
    ← twoThreeGluedChartPoint_eq_global S j hS] at eq
  have raw := congrArg (fun q : Over.mk (Spec.map (CommRingCat.ofHom (Int.castRingHom S))) ⟶
    Over.mk (markedSchemeBase (lineLaws ℤ) (fun _ => 2) (fun _ => 1)) => q.left) eq
  simpa only [twoThreeGluedChartPoint, Over.comp_left, Over.homMk_left, Category.assoc] using raw

/-- The two actual local marked objects have the canonical marking-preserving isomorphism on the original overlap. -/
def twoThreeLocalObjects_overlapIso :=
  twoThreeSchemePullbackIso (Spec.map (CommRingCat.ofHom twoThreeOverlapTwoRingHom))
    (twoThreeSpec_base twoThreeOverlapTwoRingHom) ≪≫
  (twoThreeSchemePullbackIso (Spec.map (CommRingCat.ofHom twoThreeOverlapThreeRingHom))
    (twoThreeSpec_base twoThreeOverlapThreeRingHom)).symm

/-- The original actual global class is recovered by the actual universal marked sheaf pullback. -/
theorem twoThreeGlobalPoint_universal (R : Type) [CommRing R] :
    HEq (markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
      ((schemeMarkedPullback (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeGlobalPoint R).left
        (markedSchemeBase (lineLaws ℤ) (fun _ => 2) (fun _ => 1))).obj
          (universalMarked (lineLaws ℤ) (fun _ => 2) (fun _ => 1))))
      (markClass (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeScheme R)) :=
  (markedSchemePointEquiv_universal (lineLaws ℤ) (fun _ => 2) (fun _ => 1) _ _
    (twoThreeGlobalPoint R)).symm.trans (heq_of_eq (twoThreeGlobalPoint_class R))

/-- Where both original columns are bases, their actual classifier points are related by the original chart transition. -/
theorem twoThreeChartPoint_transition (R : Type) [CommRing R]
    (h0 : IsUnit (twoThreeColumnValue 0 : R)) (h1 : IsUnit (twoThreeColumnValue 1 : R)) :
    ∃ q : Spec (CommRingCat.of R) ⟶ chartOverlap (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1),
      q ≫ (overlapOpen (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1)).ι = (twoThreeChartPoint R 0 h0).left ∧
      q ≫ (chartTransition (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1)).hom ≫
        (overlapOpen (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
          (twoThreeColumn 1) (twoThreeColumn 0)).ι = (twoThreeChartPoint R 1 h1).left := by
  let P := lineLaws ℤ
  let b := Spec.map (CommRingCat.ofHom (Int.castRingHom R))
  let I := twoThreeColumn 0
  let J := twoThreeColumn 1
  let f := twoThreeChartPoint R 0 h0
  let g := twoThreeChartPoint R 1 h1
  let A := chartPointObject P (fun _ => 2) (fun _ => 1) I _ b f
  let B := chartPointObject P (fun _ => 2) (fun _ => 1) J _ b g
  have classA := chartPointObject_classify_markClass P (fun _ => 2) (fun _ => 1) I
    (twoThreeScheme R) (twoThreeScheme_hasBasisColumns R 0 h0)
  have classB := chartPointObject_classify_markClass P (fun _ => 2) (fun _ => 1) J
    (twoThreeScheme R) (twoThreeScheme_hasBasisColumns R 1 h1)
  let e : A.obj ≅ B.obj := ((markClass_eq_iff P (fun _ => 2) (fun _ => 1) _ _).mp
    (classA.trans classB.symm)).some
  have basisJ : hasBasisColumns P (fun _ => 2) (fun _ => 1) J A.obj := by
    intro s
    letI := B.property s
    letI := schemeMarkedMap_carrier_isIso P (fun _ => 2) (fun _ => 1) e.hom s
    exact IsIso.of_isIso_fac_right (show
      (selectedGeneratorMap (fun _ => 2) (fun _ => 1) J s ≫ A.obj.obj.marking s) ≫
        e.hom.hom.realization.hom.onSort s =
      selectedGeneratorMap (fun _ => 2) (fun _ => 1) J s ≫ B.obj.obj.marking s by
        rw [Category.assoc, e.hom.hom.preserves s])
  obtain ⟨q, hq⟩ := (chartPointObject_hasBasisColumns_iff P (fun _ => 2) (fun _ => 1)
    I J _ b f).mp basisJ
  let p := q ≫ (chartTransition P (fun _ => 2) (fun _ => 1) I J).hom ≫
    (overlapOpen P (fun _ => 2) (fun _ => 1) J I).ι
  have pb : p ≫ chartBase P (fun _ => 2) (fun _ => 1) J = b := by
    calc
      _ = q ≫ (((chartTransition P (fun _ => 2) (fun _ => 1) I J).hom ≫
          (overlapOpen P (fun _ => 2) (fun _ => 1) J I).ι) ≫
            chartBase P (fun _ => 2) (fun _ => 1) J) := Category.assoc _ _ _
      _ = q ≫ ((overlapOpen P (fun _ => 2) (fun _ => 1) I J).ι ≫
          chartBase P (fun _ => 2) (fun _ => 1) I) :=
        congrArg (fun a => q ≫ a) (chartUniversalMarked_overlap_base P (fun _ => 2) (fun _ => 1) I J)
      _ = f.left ≫ chartBase P (fun _ => 2) (fun _ => 1) I := by rw [← Category.assoc, hq]
      _ = b := f.w
  let pOver : Over.mk b ⟶ Over.mk (chartBase P (fun _ => 2) (fun _ => 1) J) := Over.homMk p pb
  let transition := chartPointObjects_overlapIso P (fun _ => 2) (fun _ => 1) b I J q f pOver hq rfl
  have eq := schemeSelectedChartOverPoint_eq_of_iso P (fun _ => 2) (fun _ => 1) J
    (chartPointObject P (fun _ => 2) (fun _ => 1) J _ b pOver).property B.property
    (transition ≪≫ e)
  have recoverP := congrArg Discrete.as
    (chartClassifierFunctor_chartPointObject P (fun _ => 2) (fun _ => 1) J _ b pOver)
  have recoverG := congrArg Discrete.as
    (chartClassifierFunctor_chartPointObject P (fun _ => 2) (fun _ => 1) J _ b g)
  exact ⟨q, hq, congrArg (fun t : Over.mk b ⟶
    Over.mk (chartBase P (fun _ => 2) (fun _ => 1) J) => t.left)
      (recoverP.symm.trans (eq.trans recoverG))⟩

/-- On the actual overlap D(6), the original two local-basis classifiers use the original transition. -/
theorem twoThreeOverlap_chartTransition :
    ∃ q : Spec (CommRingCat.of (Localization.Away (6 : ℤ))) ⟶
        chartOverlap (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn 0) (twoThreeColumn 1),
      q ≫ (overlapOpen (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1)).ι =
        (twoThreeChartPoint (Localization.Away (6 : ℤ)) 0 (twoThreeOverlapColumn_isUnit 0)).left ∧
      q ≫ (chartTransition (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1)).hom ≫
        (overlapOpen (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
          (twoThreeColumn 1) (twoThreeColumn 0)).ι =
        (twoThreeChartPoint (Localization.Away (6 : ℤ)) 1 (twoThreeOverlapColumn_isUnit 1)).left :=
  twoThreeChartPoint_transition (Localization.Away (6 : ℤ))
    (twoThreeOverlapColumn_isUnit 0) (twoThreeOverlapColumn_isUnit 1)

/-- A marked isomorphism transports a specified actual original-column basis. -/
private theorem basisColumns_of_markedIso {T : Scheme}
    {b : T ⟶ Spec (CommRingCat.of ℤ)}
    {A B : SchemeMarkedRealization (lineLaws ℤ) (fun _ => 2) (fun _ => 1) b}
    (j : Fin 2) (e : A ≅ B)
    (h : hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j) B) :
    hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn j) A := by
  intro s
  letI := h s
  letI := schemeMarkedMap_carrier_isIso (lineLaws ℤ) (fun _ => 2) (fun _ => 1) e.hom s
  exact IsIso.of_isIso_fac_right (show
    (selectedGeneratorMap (fun _ => 2) (fun _ => 1) (twoThreeColumn j) s ≫ A.obj.marking s) ≫
      e.hom.hom.realization.hom.onSort s =
    selectedGeneratorMap (fun _ => 2) (fun _ => 1) (twoThreeColumn j) s ≫ B.obj.marking s by
      rw [Category.assoc, e.hom.hom.preserves s])

/-- The actual geometric pullbacks of the original integer object have the indicated original local bases. -/
theorem twoThreeOriginal_localBases :
    hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn 0)
      ((schemeMarkedPullback (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeLocalizationMap 2)
        (Spec.map (CommRingCat.ofHom (Int.castRingHom ℤ)))).obj (twoThreeScheme ℤ)) ∧
    hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn 1)
      ((schemeMarkedPullback (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeLocalizationMap 3)
        (Spec.map (CommRingCat.ofHom (Int.castRingHom ℤ)))).obj (twoThreeScheme ℤ)) := by
  constructor
  · intro s
    exact (basisColumns_of_markedIso (B := twoThreeScheme (Localization.Away (2 : ℤ)))
      0 (twoThreeLocalizationMarkedIso 2) twoThreeLocalTwo_hasBasisColumns) s
  · intro s
    exact (basisColumns_of_markedIso (B := twoThreeScheme (Localization.Away (3 : ℤ)))
      1 (twoThreeLocalizationMarkedIso 3) twoThreeLocalThree_hasBasisColumns) s

/-- Every chart selects one of the two original columns, so the original integer object has no global chart basis. -/
theorem twoThreeScheme_no_global_chart
    (I : ChartIndex (sig := lineSignature) (fun _ => 2) (fun _ => 1)) :
    ¬ hasBasisColumns (lineLaws ℤ) (fun _ => 2) (fun _ => 1) I (twoThreeScheme ℤ) := by
  have eq : I = twoThreeColumn (I PUnit.unit 0) := by
    funext s
    apply DFunLike.ext
    intro a
    cases s
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    rfl
  rw [eq]
  exact twoThreeScheme_not_hasBasisColumns _

/-- The actual overlap coefficient spectrum is the intersection of the two actual local-basis domains. -/
theorem twoThreeLocalizationMap_overlap :
    Set.range (twoThreeLocalizationMap 6).base =
      Set.range (twoThreeLocalizationMap 2).base ∩ Set.range (twoThreeLocalizationMap 3).base := by
  rw [twoThreeLocalizationMap_range, twoThreeLocalizationMap_range, twoThreeLocalizationMap_range]
  exact congrArg (fun U : TopologicalSpace.Opens (PrimeSpectrum ℤ) => (U : Set (PrimeSpectrum ℤ)))
    (PrimeSpectrum.basicOpen_mul (2 : ℤ) 3)

/-- The same original local classifier points, restricted from D(2) and D(3), are related by the actual chart transition. -/
theorem twoThreeLocalChartPoints_chartTransition :
    ∃ q : Spec (CommRingCat.of (Localization.Away (6 : ℤ))) ⟶
        chartOverlap (lineLaws ℤ) (fun _ => 2) (fun _ => 1) (twoThreeColumn 0) (twoThreeColumn 1),
      q ≫ (overlapOpen (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1)).ι =
        Spec.map (CommRingCat.ofHom twoThreeOverlapTwoRingHom) ≫
          (twoThreeChartPoint (Localization.Away (2 : ℤ)) 0 twoThreeColumnValue_two_isUnit).left ∧
      q ≫ (chartTransition (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
        (twoThreeColumn 0) (twoThreeColumn 1)).hom ≫
        (overlapOpen (lineLaws ℤ) (fun _ => 2) (fun _ => 1)
          (twoThreeColumn 1) (twoThreeColumn 0)).ι =
        Spec.map (CommRingCat.ofHom twoThreeOverlapThreeRingHom) ≫
          (twoThreeChartPoint (Localization.Away (3 : ℤ)) 1 twoThreeColumnValue_three_isUnit).left := by
  obtain ⟨q, h0, h1⟩ := twoThreeOverlap_chartTransition
  exact ⟨q, h0.trans (twoThreeChartPoint_natural twoThreeOverlapTwoRingHom 0
      twoThreeColumnValue_two_isUnit (twoThreeOverlapColumn_isUnit 0)).symm,
    h1.trans (twoThreeChartPoint_natural twoThreeOverlapThreeRingHom 1
      twoThreeColumnValue_three_isUnit (twoThreeOverlapColumn_isUnit 1)).symm⟩

/-- The reciprocal overlap identity now applies to the actual normalized original marking, rather than independent fractions. -/
theorem twoThreeOriginal_normalized_overlap_reciprocal :
    ∃ (f : Localization.Away (2 : ℤ) →+* Localization.Away (6 : ℤ))
      (g : Localization.Away (3 : ℤ) →+* Localization.Away (6 : ℤ)),
      f.comp (algebraMap ℤ _) = algebraMap ℤ _ ∧
      g.comp (algebraMap ℤ _) = algebraMap ℤ _ ∧
      f (twoThreeNormalizedReadout (Localization.Away (2 : ℤ)) 0
        twoThreeColumnValue_two_isUnit (Pi.single 1 1)) *
      g (twoThreeNormalizedReadout (Localization.Away (3 : ℤ)) 1
        twoThreeColumnValue_three_isUnit (Pi.single 0 1)) = 1 := by
  obtain ⟨f, g, hf, hg, reciprocal⟩ := twoThreeMarking_overlap_reciprocal
  refine ⟨f, g, hf, hg, ?_⟩
  have h2 := congrFun twoThreeLocalTwo_normalized 1
  have h3 := congrFun twoThreeLocalThree_normalized 0
  change twoThreeNormalizedReadout _ 0 twoThreeColumnValue_two_isUnit (Pi.single 1 1) = threeOverTwo at h2
  change twoThreeNormalizedReadout _ 1 twoThreeColumnValue_three_isUnit (Pi.single 0 1) = twoOverThree at h3
  rw [h2, h3]
  exact reciprocal


end
end SHIGURE.RealizationFamilies.Marked.Examples
