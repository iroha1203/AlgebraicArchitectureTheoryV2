import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Native specified fixed coefficient comparisons

Original admissibility is generated from the actual models; unit and tower preserve whole domains and values.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}}

/-- The original admissible whole shared diagram satisfies the internal empty Law presentation without any extra Law premise. -/
private def originalSharedModel (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    Models (RawShared.presentation (k := k) K) R :=
  ⟨data.obj, ⟨data.property, fun l => nomatch l⟩⟩

/-- The actual shared relation, domain and value diagram keeps the original Part II scalar unit. -/
def admissibleDataUnit (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K) :
    (admissibleDataChange (𝟙 R)).obj data ≅ data := by
  letI := (𝟙 R : R ⟶ R).hom.toRingHom.toAlgebra
  exact (admissibleProperty R K).isoMk (TensorDomainStructure.domainScalarUnit data.obj data.property)

/-- The actual shared domain data inherit the original scalar tower from their empty Law model, without strict retargeting. -/
def admissibleDataComposition {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : AdmissibleDiagrams R K) :
    (admissibleDataChange c).obj ((admissibleDataChange b).obj data) ≅
      (admissibleDataChange (b ≫ c)).obj data :=
  (admissibleProperty T K).isoMk
    ((modelProperty (RawShared.presentation (k := k) K) T).ι.mapIso
      ((scalarTower (RawShared.presentation (k := k) K) b c).app (originalSharedModel R data)))
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
section FixedCoefficients
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)


/-- Every original whole fixed datum is covered: either its native fiber is explicitly empty, or its generated admissibility yields the actual coefficient functor. -/
theorem fixed_total_coefficient_exhaustive {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    (data : TensorDomainStructure.Diagrams R K) :
    IsEmpty (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data) ∨
      ∃ admitted : data.AdmitsBaseChange,
        Nonempty (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data ⥤
          FixedTotal E names rep rep_eq kept keptRelations keptPartials S
            ((admissibleDataChange b).obj ⟨data,admitted⟩).obj) := by
  classical
  by_cases admitted : data.AdmitsBaseChange
  · exact Or.inr ⟨admitted, ⟨fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b ⟨data,admitted⟩⟩⟩
  · exact Or.inl (original_fixed_total_isEmpty E names rep rep_eq kept keptRelations keptPartials R data admitted)

/-- The full original changed H retains the native scalar map and the actual χ on every partial-domain diagram. -/
theorem fixed_total_coefficient_state {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K)
    {X Y : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj} (H : X ⟶ Y) :
    HEq (((fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data).map H).val.fiber)
      (@CategoryStruct.comp ((mixedCoefficientFamily E).fiber S X.val.base)
        ((mixedCoefficientFamily E).fiber S X.val.base).str.toCategoryStruct _ _ _
        (((mixedCoefficientFamily E).coefficientChange b X.val.base).map H.val.fiber)
        (((mixedCoefficientFamily E).interchange b H.val.base).hom.app Y.val.fiber)) :=
  mixedTotalCoefficientChange_state E b H.val

/-- Every native fixed change and every independent endpoint comparison are changed by the existing groupoid functor. -/
def fixedTotalCoefficientChanges {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K) :
    ChangeGroupoid (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) ⥤
      ChangeGroupoid (FixedTotal E names rep rep_eq kept keptRelations keptPartials S ((admissibleDataChange b).obj data).obj) :=
  mapChanges (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data)

/-- Coefficient transport retains the entire original endpoint comparison iso rather than a new comparison input. -/
theorem fixed_total_coefficient_comparison {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K)
    {X Y : ChangeGroupoid (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj)} (c : X ⟶ Y) :
    ((fixedTotalCoefficientChanges E names rep rep_eq kept keptRelations keptPartials b data).map c).iso =
      (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data).mapArrow.mapIso c.iso := rfl

/-- Actual specified fixed coefficient transport acts on all lengths of the existing nerve. -/
def fixedTotalCoefficientNerve {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K) (n : ℕ) :
    ChangeNerveGroupoid (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) n ⥤
      ChangeNerveGroupoid (FixedTotal E names rep rep_eq kept keptRelations keptPartials S ((admissibleDataChange b).obj data).obj) n :=
  changeNerveMap (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data) n

/-- The full Segal comparison retains the original shared intermediate native iso under actual specified scalar transport. -/
def fixedTotalCoefficientSegal {R S : CommAlgCat.{u} k} (b : R ⟶ S) (data : AdmissibleDiagrams R K) (n : ℕ) :
    fixedTotalCoefficientNerve E names rep rep_eq kept keptRelations keptPartials b data (n + 2) ⋙
        (changeNerveSegalStep (FixedTotal E names rep rep_eq kept keptRelations keptPartials S ((admissibleDataChange b).obj data).obj) n).functor ≅
      (changeNerveSegalStep (FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) n).functor ⋙
        changeNervePairMap (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data) n :=
  changeNerveSegalStep_naturality (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data) n
end FixedCoefficients
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory TensorRealization
variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- Equality transport of an entire specified diagram is identity on its original carrier modules. -/
private theorem domain_eq_to_hom_on_sort_heq {R : Type u} [CommRing R]
    {X Y : TensorDomainStructure.Diagrams R K} (h : X = Y) (s : K.SortType) :
    HEq (((eqToHom h).val s).hom) (LinearMap.id : X.carrier s →ₗ[R] X.carrier s) := by
  cases h
  rfl

/-- The original specified native unit and data unit commute on the entire actual named reduct. -/
theorem fixed_coefficient_unit_reduct_square
    (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) (A : AdmissibleFixedModels (P := P) names R data) :
    (admissibleFixedReduct (P := P) names R).map ((scalarUnit P R).hom.app A.val) ≫
        eqToHom A.property =
      eqToHom (((fixedCoefficientChange (P := P) names (𝟙 R) data).obj A).property) ≫
        (admissibleDataUnit R data).hom := by
  letI := (𝟙 R : R ⟶ R).hom.toRingHom.toAlgebra
  rcases A with ⟨A, rfl⟩
  let data₀ := (admissibleFixedReduct (P := P) names R).obj A
  let A₀ : AdmissibleFixedModels (P := P) names R data₀ := ⟨A,rfl⟩
  let changed := (fixedCoefficientChange (P := P) names (𝟙 R) data₀).obj A₀
  have hchanged := congrArg ObjectProperty.FullSubcategory.obj changed.property
  simp only [eqToHom_refl, Category.comp_id]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]
  apply TensorDomainStructure.hom_ext
  intro s
  have castIdentity := eq_of_heq (domain_eq_to_hom_on_sort_heq hchanged s)
  change (TensorRealization.scalarUnit (k := R) (M := A.obj.carrier (names.val.onSort s))).toLinearMap =
    (TensorRealization.scalarUnit (k := R) (M := A.obj.carrier (names.val.onSort s))).toLinearMap.comp
      (((eqToHom hchanged).val s).hom)
  rw [castIdentity, LinearMap.comp_id]

/-- The native specified scalar tower retains all submodules and values while comparing both actual data fibers. -/
theorem fixed_coefficient_tower_reduct_square
    (names : Subsignature K P.signature)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : AdmissibleDiagrams R K) (A : AdmissibleFixedModels (P := P) names R data) :
    let Ab := (fixedCoefficientChange (P := P) names b data).obj A
    let Abc := (fixedCoefficientChange (P := P) names c ((admissibleDataChange b).obj data)).obj Ab
    let Adirect := (fixedCoefficientChange (P := P) names (b ≫ c) data).obj A
    (admissibleFixedReduct (P := P) names T).map ((scalarTower P b c).hom.app A.val) ≫
        eqToHom Adirect.property =
      eqToHom Abc.property ≫ (admissibleDataComposition b c data).hom := by
  letI := b.hom.toRingHom.toAlgebra
  letI := c.hom.toRingHom.toAlgebra
  letI := (b ≫ c).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  dsimp only
  rcases A with ⟨A,rfl⟩
  let data₀ := (admissibleFixedReduct (P := P) names R).obj A
  let A₀ : AdmissibleFixedModels (P := P) names R data₀ := ⟨A,rfl⟩
  let Ab := (fixedCoefficientChange (P := P) names b data₀).obj A₀
  let Abc := (fixedCoefficientChange (P := P) names c ((admissibleDataChange b).obj data₀)).obj Ab
  let Adirect := (fixedCoefficientChange (P := P) names (b ≫ c) data₀).obj A₀
  have hiterated := congrArg ObjectProperty.FullSubcategory.obj Abc.property
  have hdirect := congrArg ObjectProperty.FullSubcategory.obj Adirect.property
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]
  apply TensorDomainStructure.hom_ext
  intro s
  have castIterated := eq_of_heq (domain_eq_to_hom_on_sort_heq hiterated s)
  have castDirect := eq_of_heq (domain_eq_to_hom_on_sort_heq hdirect s)
  let tower := (TensorRealization.scalarTower (k := R) (R := S) (S := T)
    (M := A.obj.carrier (names.val.onSort s))).toLinearMap
  change (((eqToHom hdirect).val s).hom).comp tower =
    tower.comp (((eqToHom hiterated).val s).hom)
  rw [castDirect, castIterated, LinearMap.id_comp, LinearMap.comp_id]
end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory Opposite TensorRealization
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
section FixedCoefficients
variable (E : J ⥤ Presentation k) (names : ∀ i, Subsignature K (E.obj i).signature)
  (rep : ∀ {i l : J}, (i ⟶ l) → Interpretation (E.obj i) (E.obj l))
  (rep_eq : ∀ {i l : J} (f : i ⟶ l), (rep f).arrow = E.map f)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)


/-- The original specified native unit enters the actual total category through the existing native fiber inclusion. -/
def fixedTotalNativeUnit (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (A : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) :
    (mixedTotalCoefficientChange E (𝟙 R)).obj A.val ≅ A.val :=
  (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E R) A.val.base).mapIso
    ((scalarUnit (E.obj A.val.base) R).app A.val.fiber)

/-- The actual unit compares the whole original native model and actual shared-domain data in their two distinct data fibers. -/
theorem fixed_total_native_unit_square (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (A : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) :
    (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).map
        (fixedTotalNativeUnit E names rep rep_eq kept keptRelations keptPartials R data A).hom ≫ eqToHom A.property =
      eqToHom (((fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials (𝟙 R) data).obj A).property) ≫
        (admissibleDataUnit R data).hom.hom := by
  change (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials R).map
      (NativeFixedReduct.verticalArrow (mixedModels E R) A.val.base
        ((scalarUnit (E.obj A.val.base) R).hom.app A.val.fiber)) ≫ eqToHom A.property = _
  rw [fixedTotalReduct_vertical]
  have original := congrArg (fun h => h.hom)
    (fixed_coefficient_unit_reduct_square (P := E.obj A.val.base) (names A.val.base) R data
      (ofOriginalFixed (P := E.obj A.val.base) (names A.val.base) R data
        (⟨A.val.fiber,A.property⟩ : FixedModels (P := E.obj A.val.base) (names A.val.base) R data.obj)))
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] using original

/-- The original specified native scalar-tower iso enters the actual total category, retaining all relation and partial-value data. -/
def fixedTotalNativeComposition {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : AdmissibleDiagrams R K) (A : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) :
    (mixedTotalCoefficientChange E c).obj ((mixedTotalCoefficientChange E b).obj A.val) ≅
      (mixedTotalCoefficientChange E (b ≫ c)).obj A.val :=
  (Pseudofunctor.CoGrothendieck.ι (mixedSemantics E T) A.val.base).mapIso
    ((scalarTower (E.obj A.val.base) b c).app A.val.fiber)

/-- Two actual coefficient stages commute with the original model and shared-domain data tower comparisons, without an arbitrary retarget. -/
theorem fixed_total_native_composition_square {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
    (data : AdmissibleDiagrams R K) (A : FixedTotal E names rep rep_eq kept keptRelations keptPartials R data.obj) :
    let Ab := (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials b data).obj A
    let Abc := (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials c ((admissibleDataChange b).obj data)).obj Ab
    let Adirect := (fixedTotalCoefficientChange E names rep rep_eq kept keptRelations keptPartials (b ≫ c) data).obj A
    (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials T).map
        (fixedTotalNativeComposition E names rep rep_eq kept keptRelations keptPartials b c data A).hom ≫ eqToHom Adirect.property =
      eqToHom Abc.property ≫ (admissibleDataComposition b c data).hom.hom := by
  dsimp only
  change (fixedTotalReduct E names rep rep_eq kept keptRelations keptPartials T).map
      (NativeFixedReduct.verticalArrow (mixedModels E T) A.val.base
        ((scalarTower (E.obj A.val.base) b c).hom.app A.val.fiber)) ≫ _ = _
  rw [fixedTotalReduct_vertical]
  have original := congrArg (fun h => h.hom)
    (fixed_coefficient_tower_reduct_square (P := E.obj A.val.base) (names A.val.base) b c data
      (ofOriginalFixed (P := E.obj A.val.base) (names A.val.base) R data
        (⟨A.val.fiber,A.property⟩ : FixedModels (P := E.obj A.val.base) (names A.val.base) R data.obj)))
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] using original
end FixedCoefficients
end SHIGURE.SemanticChanges.TensorTheory.Specified
