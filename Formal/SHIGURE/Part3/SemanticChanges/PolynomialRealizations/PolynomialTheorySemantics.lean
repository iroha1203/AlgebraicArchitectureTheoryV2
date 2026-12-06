import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModelCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationCoefficients
import Formal.SHIGURE.Part1.ModelSemantics

/-! # General typed theory pullbacks of natural polynomial model categories

Setting 7.1 permits all typed interpretations between polynomial vocabularies.
The theory category below is the existing full subcategory with no relation or
partial-operation symbols. Its arrows remain the Part I derivability quotient.
No degree condition is imposed on this unrestricted model category.

## Implementation notes

Native Part I pullback supplies the maps on independent all-algebra models.
The original rank family is reindexed by the actual sort map. Equality of
interpretations is proved on entire models and entire natural linear maps
before taking the existing quotient of theory arrows.
-/

universe u
noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges

/-- The existing full theory subcategory on the polynomial primitive vocabulary. -/
abbrev PolynomialTheory := ObjectProperty.FullSubcategory
  (fun T : Theory.{u} => IsEmpty T.signature.Rel ∧ IsEmpty T.signature.Partial)

/-- The polynomial vocabulary's relation family is empty by its original theory condition. -/
instance (T : PolynomialTheory.{u}) : IsEmpty T.obj.signature.Rel := T.property.1

/-- The polynomial vocabulary's partial family is empty by its original theory condition. -/
instance (T : PolynomialTheory.{u}) : IsEmpty T.obj.signature.Partial := T.property.2

variable {R : Type u} [CommRing R] {S T V : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]

/-- Retain the original rank family while evaluating every replacement term by native interpretation. -/
def interpretationPullbackObject (i : Interpretation S T) (A : NaturalModels R T) : NaturalModels R S :=
  ⟨A.1 ∘ i.onSort, A.2.interpretationPullback i⟩

/-- Every original all-algebra linear map is reindexed at the interpreted sort.
Its preservation is generated from the actual Part I pullback of model arrows. -/
def interpretationPullbackHom (i : Interpretation S T) {A B : NaturalModels R T} (f : A ⟶ B) :
    interpretationPullbackObject i A ⟶ interpretationPullbackObject i B :=
  NaturalModels.homOfNative (fun s => f.val (i.onSort s))
    (fun K _ _ => eqToHom (A.2.interpretationPullback_evaluate i K) ≫
      i.pullback.map (f.realModelHom K) ≫ eqToHom (B.2.interpretationPullback_evaluate i K).symm)
    (fun K _ _ s x => by
      simp only [Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
        NaturalLinearPrimitiveChange.realModelHom_apply]
      rfl)

/-- The actual theory pullback on independent natural model objects and all their linear maps. -/
def interpretationPullbackFunctor (i : Interpretation S T) : NaturalModels R T ⥤ NaturalModels R S where
  obj := interpretationPullbackObject i
  map := interpretationPullbackHom i
  map_id A := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl
  map_comp f g := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl

/-- The model object is the original rank and the whole independent interpreted natural model. -/
@[simp] theorem interpretationPullbackFunctor_obj (i : Interpretation S T) (A : NaturalModels R T) :
    (interpretationPullbackFunctor i).obj A = ⟨A.1 ∘ i.onSort, A.2.interpretationPullback i⟩ := rfl

/-- All point maps retain exactly the original map's component at the translated sort. -/
@[simp] theorem interpretationPullbackFunctor_map_apply (i : Interpretation S T)
    {A B : NaturalModels R T} (f : A ⟶ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : S.signature.SortType)
    (x : Fin (A.1 (i.onSort s)) → K) :
    ((interpretationPullbackFunctor i).map f).val.app K s x = f.val.app K (i.onSort s) x := rfl

/-- Point evaluation commutes with the complete original Part I model pullback functor. -/
theorem interpretationPullbackFunctor_evaluate (i : Interpretation S T)
    (K : Type u) [CommRing K] [Algebra R K] :
    interpretationPullbackFunctor (R := R) i ⋙ NaturalModels.evaluate K =
      NaturalModels.evaluate K ⋙ i.pullback := by
  refine CategoryTheory.Functor.ext
    (fun (A : NaturalModels R T) => A.2.interpretationPullback_evaluate i K) ?_
  intro A B f
  apply Model.hom_ext
  intro s x
  simp only [Functor.comp_map, Model.comp_apply, Model.eqToHom_apply,
    NaturalModels.evaluate_map_apply, interpretationPullbackFunctor_map_apply,
    Interpretation.pullback_map_apply]
  rfl

/-- The actual identity interpretation fixes the complete model category action. -/
theorem interpretationPullbackFunctor_identity :
    interpretationPullbackFunctor (R := R) (Interpretation.identity T) = 𝟭 (NaturalModels R T) := by
  have objects (A : NaturalModels R T) :
      (interpretationPullbackFunctor (Interpretation.identity T)).obj A = A := by
    rcases A with ⟨rank, A⟩
    change (⟨rank, A.interpretationPullback (Interpretation.identity T)⟩ : NaturalModels R T) = ⟨rank, A⟩
    exact Sigma.ext rfl (heq_of_eq A.interpretationPullback_identity)
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply NaturalModels.hom_ext
  intro K inst alg s x
  simp only [Functor.id_map, NaturalModels.comp_apply, NaturalModels.eqToHom_apply,
    interpretationPullbackFunctor_map_apply]; rfl

/-- Arbitrary typed interpretations compose in the native contravariant order on all maps. -/
theorem interpretationPullbackFunctor_comp (v : Interpretation T V) (i : Interpretation S T) :
    interpretationPullbackFunctor (R := R) (v.comp i) =
      interpretationPullbackFunctor v ⋙ interpretationPullbackFunctor i := by
  have objects (A : NaturalModels R V) :
      (interpretationPullbackFunctor (v.comp i)).obj A =
        (interpretationPullbackFunctor v ⋙ interpretationPullbackFunctor i).obj A := by
    rcases A with ⟨rank, A⟩
    change (⟨(rank ∘ v.onSort) ∘ i.onSort, A.interpretationPullback (v.comp i)⟩ : NaturalModels R S) =
      ⟨(rank ∘ v.onSort) ∘ i.onSort, (A.interpretationPullback v).interpretationPullback i⟩
    exact Sigma.ext rfl (heq_of_eq (NaturalModel.interpretationPullback_comp v i A))
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply NaturalModels.hom_ext
  intro K inst alg s x
  simp only [Functor.comp_map, NaturalModels.comp_apply, NaturalModels.eqToHom_apply,
    interpretationPullbackFunctor_map_apply]; rfl

/-- The existing Part I interpretation equivalence identifies the entire natural-model action,
including the original rank family and all independent all-algebra linear arrows. -/
theorem interpretationPullbackFunctor_equivalent {i l : Interpretation S T} (same : i.Equivalent l) :
    interpretationPullbackFunctor (R := R) i = interpretationPullbackFunctor l := by
  have sorts := same.onSort_eq
  rcases i with ⟨f, it, itot, iq, ipd, idp, il⟩
  rcases l with ⟨g, lt, ltot, lq, lpd, ldp, ll⟩
  cases sorts
  let left : Interpretation S T := ⟨f, it, itot, iq, ipd, idp, il⟩
  let right : Interpretation S T := ⟨f, lt, ltot, lq, lpd, ldp, ll⟩
  have native : left.pullback = right.pullback := Interpretation.pullback_eq_of_equivalent same
  have objects (A : NaturalModels R T) :
      (interpretationPullbackFunctor left).obj A = (interpretationPullbackFunctor right).obj A := by
    rcases A with ⟨rank, A⟩
    change (⟨rank ∘ f, A.interpretationPullback left⟩ : NaturalModels R S) =
      ⟨rank ∘ f, A.interpretationPullback right⟩
    have models : A.interpretationPullback left = A.interpretationPullback right := by
      apply Subtype.ext
      apply NaturalStructure.eq_of_toStructure_eq
      intro K inst alg
      change ((A.interpretationPullback left).evaluate K).obj =
        ((A.interpretationPullback right).evaluate K).obj
      rw [NaturalModel.interpretationPullback_evaluate, NaturalModel.interpretationPullback_evaluate, native]
    exact congrArg (fun B : NaturalModel R S (rank ∘ f) => (⟨rank ∘ f, B⟩ : NaturalModels R S)) models
  change interpretationPullbackFunctor left = interpretationPullbackFunctor right
  refine CategoryTheory.Functor.ext objects ?_
  intro A B h
  apply NaturalModels.hom_ext
  intro K inst alg s x
  simp only [NaturalModels.comp_apply, NaturalModels.eqToHom_apply,
    interpretationPullbackFunctor_map_apply]; rfl

namespace PolynomialTheory

variable {P Q W : PolynomialTheory.{u}}

/-- Act by the existing derivability-quotiented theory arrow, without choosing extra proof data. -/
def modelPullback (f : P ⟶ Q) : NaturalModels R Q.obj ⥤ NaturalModels R P.obj :=
  Quotient.liftOn f.hom (fun i => interpretationPullbackFunctor i)
    (fun _ _ same => interpretationPullbackFunctor_equivalent same)

/-- A raw representative reads the actual general typed natural-model pullback. -/
@[simp] theorem modelPullback_representative (i : Interpretation P.obj Q.obj) :
    modelPullback (R := R) (ObjectProperty.homMk (Theory.ofInterpretation i) : P ⟶ Q) =
      interpretationPullbackFunctor i := rfl

/-- Identity in the actual quotient theory category acts as identity on every model and map. -/
@[simp] theorem modelPullback_id (P : PolynomialTheory.{u}) :
    modelPullback (R := R) (𝟙 P) = 𝟭 (NaturalModels R P.obj) :=
  interpretationPullbackFunctor_identity

/-- The actual quotient action preserves composition in the contravariant order. -/
theorem modelPullback_comp (f : P ⟶ Q) (g : Q ⟶ W) :
    modelPullback (R := R) (f ≫ g) = modelPullback g ⋙ modelPullback f := by
  exact Quotient.inductionOn₂
    (motive := fun (a : P.obj ⟶ Q.obj) (b : Q.obj ⟶ W.obj) =>
      modelPullback (R := R) (ObjectProperty.homMk (a ≫ b) : P ⟶ W) =
        modelPullback (ObjectProperty.homMk b : Q ⟶ W) ⋙
          modelPullback (ObjectProperty.homMk a : P ⟶ Q))
    f.hom g.hom (fun i v => by
      change interpretationPullbackFunctor (v.comp i) =
        interpretationPullbackFunctor v ⋙ interpretationPullbackFunctor i
      exact interpretationPullbackFunctor_comp v i)

/-- The fixed-coefficient polynomial theory row takes values in the actual natural-model categories. -/
def modelSemantics (R : Type u) [CommRing R] : PolynomialTheory.{u}ᵒᵖ ⥤ Cat.{u+1,u+1} where
  obj T := Cat.of (NaturalModels R T.unop.obj)
  map f := (modelPullback f.unop).toCatHom
  map_id P := Cat.ext (modelPullback_id P.unop)
  map_comp f g := Cat.ext (modelPullback_comp g.unop f.unop)

/-- The theory-row fiber is the original sigma of ranks and independent natural models. -/
@[simp] theorem modelSemantics_obj (P : PolynomialTheory.{u}ᵒᵖ) :
    (modelSemantics R).obj P = Cat.of (NaturalModels R P.unop.obj) := rfl

end PolynomialTheory

end SHIGURE.PolynomialRealizations
