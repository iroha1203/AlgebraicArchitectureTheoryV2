import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorModels

/-! # Actual coefficient transport of whole fixed native tensor reducts

The primitive coefficient square proves that native scalar extension sends
every map fixing the original shared reduct to a map fixing its scalar image.
The fixed data themselves retain the native unit and tower comparisons.
-/

universe u v w z a b c d

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

variable {C : Type u} {D : Type v} {C' : Type w} {D' : Type z}
  [Category.{a} C] [Category.{b} D] [Category.{c} C'] [Category.{d} D']

/-- An actual commuting native square induces the existing fiber functor. -/
def transport (p : C ⥤ D) (q : C' ⥤ D') (L : C ⥤ C') (M : D ⥤ D')
    (square : p ⋙ M = L ⋙ q) (data : D) : p.Fiber data ⥤ q.Fiber (M.obj data) :=
  Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ L) (by
    change Functor.Fiber.fiberInclusion ⋙ (L ⋙ q) = _
    rw [← square]
    change (Functor.Fiber.fiberInclusion ⋙ p) ⋙ M = _
    rw [Functor.Fiber.fiberInclusion_comp_eq_const]
    exact Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (M.map_id data)))

/-- Fiber transport retains the entire actual image native model. -/
@[simp] theorem transport_obj_val (p : C ⥤ D) (q : C' ⥤ D')
    (L : C ⥤ C') (M : D ⥤ D') (square : p ⋙ M = L ⋙ q) (data : D)
    (X : p.Fiber data) : ((transport p q L M square data).obj X).val = L.obj X.val := rfl

/-- Every actual native map, including noninvertible ones, is retained whole. -/
@[simp] theorem transport_map_val (p : C ⥤ D) (q : C' ⥤ D')
    (L : C ⥤ C') (M : D ⥤ D') (square : p ⋙ M = L ⋙ q) (data : D)
    {X Y : p.Fiber data} (h : X ⟶ Y) :
    ((transport p q L M square data).map h).val = L.map h.val := rfl

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- Scalar extension of the original whole native fixed tensor structure. -/
def fixedDataChange {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    TensorStructure R K ⥤ TensorStructure S K := by
  letI := f.hom.toRingHom.toAlgebra
  exact extendStructureFunctor R S K

/-- The native scalar extension and actual named reduct commute on all models and maps. -/
theorem fixedCoefficientSquare (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    fixedReduct (P := P) names R ⋙ fixedDataChange f = coefficientChange P f ⋙ fixedReduct (P := P) names S := by
  letI := f.hom.toRingHom.toAlgebra
  change (modelsProperty P R).ι ⋙
      (pullback (Substitution.ofNames (k := R) names.val) ⋙ extendStructureFunctor R S K) =
    (modelsProperty P R).ι ⋙
      (extendStructureFunctor R S P.signature ⋙ pullback (Substitution.ofNames (k := S) names.val))
  rw [coefficient_square, mapScalars_names]

/-- Every whole fixed native model and every fixed map admits its actual scalar extension. -/
def fixedCoefficientChange (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : TensorStructure R K) :
    FixedModels (P := P) names R data ⥤ FixedModels (P := P) names S ((fixedDataChange f).obj data) :=
  NativeFixedReduct.transport (fixedReduct (P := P) names R) (fixedReduct (P := P) names S)
    (coefficientChange P f) (fixedDataChange f) (fixedCoefficientSquare (P := P) names f) data

/-- Fixed coefficient transport keeps the complete original native model image. -/
@[simp] theorem fixedCoefficientChange_obj (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : TensorStructure R K)
    (X : FixedModels (P := P) names R data) :
    ((fixedCoefficientChange (P := P) names f data).obj X).val = (coefficientChange P f).obj X.val := rfl

/-- Fixed coefficient transport keeps the complete original native model map. -/
@[simp] theorem fixedCoefficientChange_map (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : TensorStructure R K)
    {X Y : FixedModels (P := P) names R data} (h : X ⟶ Y) :
    ((fixedCoefficientChange (P := P) names f data).map h).val = (coefficientChange P f).map h.val := rfl

/-- The changed native map satisfies the identity condition on every primitive of the scalar-image reduct. -/
theorem fixedCoefficientChange_fixes (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : TensorStructure R K)
    {X Y : FixedModels (P := P) names R data} (h : X ⟶ Y) :
    NativeFixedReduct.Fixes (fixedReduct (P := P) names S)
      ((fixedCoefficientChange (P := P) names f data).obj X) ((fixedCoefficientChange (P := P) names f data).obj Y)
      ((coefficientChange P f).map h.val) :=
  (NativeFixedReduct.fixes_iff (fixedReduct (P := P) names S) _ _ _).2
    ((fixedCoefficientChange (P := P) names f data).map h).property

/-- Every original carrier map is changed by its actual native linear scalar extension. -/
theorem fixedCoefficientChange_onSort (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : TensorStructure R K)
    {X Y : FixedModels (P := P) names R data} (h : X ⟶ Y) (s) :
    letI := f.hom.toRingHom.toAlgebra
    ((fixedCoefficientChange (P := P) names f data).map h).val.hom.onSort s =
      (extendStructureMap S h.val.hom).onSort s := rfl

/-- The original shared tensor data retain the native scalar-unit comparison. -/
def fixedDataUnit (R : CommAlgCat.{u} k) (data : TensorStructure R K) :
    (fixedDataChange (𝟙 R)).obj data ≅ data := by
  letI := (𝟙 R : R ⟶ R).hom.toRingHom.toAlgebra
  exact structureScalarUnit data

/-- The whole shared tensor data retain the native two-stage scalar comparison. -/
def fixedDataComposition {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (data : TensorStructure R K) :
    (fixedDataChange g).obj ((fixedDataChange f).obj data) ≅
      (fixedDataChange (f ≫ g)).obj data := by
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := (f ≫ g).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact structureScalarTower (k := R) (R := S) (S := T) data

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- The native admissibility predicate, before imposing any presentation Laws. -/
def admissibleProperty (R : Type u) [CommRing R] (sig : Signature.{u}) :
    ObjectProperty (TensorDomainStructure.Diagrams R sig) :=
  fun A => A.AdmitsBaseChange

/-- Whole native specified diagrams satisfying their existing base-change condition. -/
abbrev AdmissibleDiagrams (R : Type u) [CommRing R] (sig : Signature.{u}) :=
  (admissibleProperty R sig).FullSubcategory

/-- The original native coefficient change on every admissible diagram and map. -/
def admissibleDataChange {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    AdmissibleDiagrams R K ⥤ AdmissibleDiagrams S K := by
  letI := f.hom.toRingHom.toAlgebra
  exact {
    obj := fun A => ⟨TensorDomainStructure.extend S A.obj A.property, fun p =>
      specifiedDomain_admits_extended (k := R) (R := S) (A.obj.dom p) (A.property p)⟩
    map := fun {A B} h => ObjectProperty.homMk
      (TensorDomainStructure.extendHom S A.property B.property h.hom)
    map_id := fun A => ObjectProperty.hom_ext _
      (TensorDomainStructure.extendHom_id S A.property)
    map_comp := fun {A B C} h g => ObjectProperty.hom_ext _
      (TensorDomainStructure.extendHom_comp S A.property B.property C.property h.hom g.hom) }

/-- Named restriction proves native admissibility of all the shared partial domains. -/
def admissibleFixedReduct (names : Subsignature K P.signature) (R : CommAlgCat.{u} k) :
    Models P R ⥤ AdmissibleDiagrams R K :=
  (admissibleProperty R K).lift (fixedReduct (P := P) names R) (fun A =>
    domain_admits_baseChange (fixedNamesSubstitution (P := P) names R) A.obj A.property.1)

/-- Models with the whole actual admissible shared reduct fixed. -/
abbrev AdmissibleFixedModels (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) :=
  (admissibleFixedReduct (P := P) names R).Fiber data

/-- Changing coefficients of a named program retains exactly the original primitive names and types. -/
theorem fixedNamesSubstitution_mapScalars (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (fixedNamesSubstitution (P := P) names R).mapScalars f.hom.toRingHom =
      fixedNamesSubstitution (P := P) names S := by
  simp only [fixedNamesSubstitution, SpecifiedDomainSubstitution.mapScalars, mapScalars_names]

/-- Equal native admissible objects and identical original linear maps determine equal whole arrows. -/
private theorem admissibleHom_heq {R : Type u} [CommRing R]
    {A B C D : AdmissibleDiagrams R K} (ac : A = C) (bd : B = D)
    {h : A ⟶ B} {g : C ⟶ D} (maps : HEq h.hom.val g.hom.val) : HEq h g := by
  subst C
  subst D
  exact heq_of_eq (ObjectProperty.hom_ext _ (Subtype.ext (eq_of_heq maps)))

/-- The actual native coefficient square preserves all fixed submodules and values on every model and map. -/
theorem admissibleFixedCoefficientSquare (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    admissibleFixedReduct (P := P) names R ⋙ admissibleDataChange f =
      coefficientChange P f ⋙ admissibleFixedReduct (P := P) names S := by
  letI := f.hom.toRingHom.toAlgebra
  have objects (A : Models P R) :
      ((admissibleFixedReduct (P := P) names R ⋙ admissibleDataChange f).obj A) =
        ((coefficientChange P f ⋙ admissibleFixedReduct (P := P) names S).obj A) := by
    apply ObjectProperty.FullSubcategory.ext
    have square := domain_coefficient_square (R := S)
      (fixedNamesSubstitution (P := P) names R) A.obj A.property.1
    rw [show algebraMap R S = f.hom.toRingHom from rfl,
      fixedNamesSubstitution_mapScalars (P := P) names f] at square
    exact square
  exact Functor.hext objects (fun A B h => admissibleHom_heq (objects A) (objects B) HEq.rfl)

/-- Every native fixed model and every native fixed map extend to the whole scalar-image shared data. -/
def fixedCoefficientChange (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : AdmissibleDiagrams R K) :
    AdmissibleFixedModels (P := P) names R data ⥤
      AdmissibleFixedModels (P := P) names S ((admissibleDataChange f).obj data) :=
  NativeFixedReduct.transport (admissibleFixedReduct (P := P) names R)
    (admissibleFixedReduct (P := P) names S) (coefficientChange P f)
    (admissibleDataChange f) (admissibleFixedCoefficientSquare (P := P) names f) data

/-- The original whole native model is changed by the existing specified coefficient functor. -/
@[simp] theorem fixedCoefficientChange_obj (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : AdmissibleDiagrams R K)
    (A : AdmissibleFixedModels (P := P) names R data) :
    ((fixedCoefficientChange (P := P) names f data).obj A).val =
      (coefficientChange P f).obj A.val := rfl

/-- The original whole native model map is retained, including all partial-domain values. -/
@[simp] theorem fixedCoefficientChange_map (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : AdmissibleDiagrams R K)
    {A B : AdmissibleFixedModels (P := P) names R data} (h : A ⟶ B) :
    ((fixedCoefficientChange (P := P) names f data).map h).val =
      (coefficientChange P f).map h.val := rfl

/-- The fixed-sort identity equation holds on the full scalar-image shared primitive reduct. -/
theorem fixedCoefficientChange_fixes (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : AdmissibleDiagrams R K)
    {A B : AdmissibleFixedModels (P := P) names R data} (h : A ⟶ B) :
    NativeFixedReduct.Fixes (admissibleFixedReduct (P := P) names S)
      ((fixedCoefficientChange (P := P) names f data).obj A)
      ((fixedCoefficientChange (P := P) names f data).obj B)
      ((coefficientChange P f).map h.val) :=
  (NativeFixedReduct.fixes_iff (admissibleFixedReduct (P := P) names S) _ _ _).2
    ((fixedCoefficientChange (P := P) names f data).map h).property

/-- Forgetting the already proved admissibility keeps the same entire fixed primitive reduct. -/
def forgetAdmissibleFixed (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) :
    AdmissibleFixedModels (P := P) names R data ⥤ FixedModels (P := P) names R data.obj :=
  NativeFixedReduct.transport (admissibleFixedReduct (P := P) names R)
    (fixedReduct (P := P) names R) (𝟭 (Models P R)) (admissibleProperty R K).ι rfl data

/-- Every original fixed object acquires its derived native admissibility without changing its model. -/
def ofOriginalFixed (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) (A : FixedModels (P := P) names R data.obj) :
    AdmissibleFixedModels (P := P) names R data :=
  ⟨A.val, ObjectProperty.FullSubcategory.ext A.property⟩

/-- Forgetting the derived native admissibility returns each whole original fixed model. -/
@[simp] theorem forgetAdmissibleFixed_ofOriginal (names : Subsignature K P.signature)
    (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (A : FixedModels (P := P) names R data.obj) :
    (forgetAdmissibleFixed (P := P) names R data).obj (ofOriginalFixed (P := P) names R data A) = A :=
  Subtype.ext rfl

/-- Every fixed model with its original admissible shared data survives the other whole-object round trip. -/
@[simp] theorem ofOriginalFixed_forget (names : Subsignature K P.signature)
    (R : CommAlgCat.{u} k) (data : AdmissibleDiagrams R K)
    (A : AdmissibleFixedModels (P := P) names R data) :
    ofOriginalFixed (P := P) names R data ((forgetAdmissibleFixed (P := P) names R data).obj A) = A :=
  Subtype.ext rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified
