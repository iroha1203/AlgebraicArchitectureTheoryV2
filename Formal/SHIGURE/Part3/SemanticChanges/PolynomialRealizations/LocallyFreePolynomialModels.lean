import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelCategory

/-! # Locally free polynomial models without a chosen degree bound

The objects retain the original independent sheaf operations, their rank
labels and their Laws on every test scheme. Degree bounds are separate
properties. Arrows are arbitrary primitive-preserving module-sheaf maps;
neither their rectangular shapes nor their invertibility are restricted.
The existing bounded models and every one of their heterogeneous arrows
embed by retaining the literal structure and raw sheaf maps.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

/-- Actual independent structures with specified locally free ranks and all original test Laws. -/
abbrev LocallyFreePolynomialModels (X : Scheme.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :=
  Σ rank : T.signature.SortType → ℕ,
    { A : SheafPolynomialStructure X T.signature //
      (∀ s, IsFiniteLocallyFreeOfRank (A.carrier s) (rank s)) ∧
        ∀ (Y : Scheme.{u}) (g : Y ⟶ X), T.Holds (A.toStructure Y g) }

namespace LocallyFreePolynomialModels

variable {X : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The original sheaf structure is unchanged by the degree-free presentation. -/
abbrev str (A : LocallyFreePolynomialModels X T) : SheafPolynomialStructure X T.signature :=
  A.2.val

/-- Evaluation keeps the actual native model and each original Law. -/
def toModel (A : LocallyFreePolynomialModels X T) (Y : Scheme.{u}) (g : Y ⟶ X) : Model T :=
  ⟨A.str.toStructure Y g, A.2.property.2 Y g⟩

/-- All actual module-sheaf families, allowing different endpoint rank labels. -/
abbrev CarrierMaps (A B : LocallyFreePolynomialModels X T) :=
  ∀ s, A.str.carrier s ⟶ B.str.carrier s

/-- The independently supplied sheaf maps act on the original module-valued test points. -/
def CarrierMaps.eval {A B : LocallyFreePolynomialModels X T} (H : CarrierMaps A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    ∀ s, (A.toModel Y g).obj.carrier s → (B.toModel Y g).obj.carrier s :=
  fun s x => x ≫ (Scheme.Modules.pullback g).map (H s)

/-- Independent sheaf maps with precisely the original primitive preservation equations. -/
structure Hom (A B : LocallyFreePolynomialModels X T) where
  /-- The entire raw module-sheaf map at every original sort. -/
  onSort : CarrierMaps A B
  /-- Every original total operation is preserved on every original test. -/
  total_comm (Y : Scheme.{u}) (g : Y ⟶ X) (f : T.signature.Total)
      (xs : Assignment (A.str.toStructure Y g).carrier (T.signature.totalArity f).inputs) :
    (A.str.toStructure Y g).total f xs ≫ (Scheme.Modules.pullback g).map (onSort _) =
      (B.str.toStructure Y g).total f (xs.map (onSort.eval Y g))
  /-- Every original marked quantity retains its specified output sort. -/
  quantity_comm (Y : Scheme.{u}) (g : Y ⟶ X) (q : T.signature.Quantity)
      (xs : Assignment (A.str.toStructure Y g).carrier (T.signature.quantityArity q).inputs) :
    (A.str.toStructure Y g).quantity q xs ≫ (Scheme.Modules.pullback g).map (onSort _) =
      (B.str.toStructure Y g).quantity q (xs.map (onSort.eval Y g))

namespace Hom

variable {A B C : LocallyFreePolynomialModels X T}

/-- Preservation proofs are propositions, so the raw sheaf family determines the arrow. -/
@[ext] theorem ext {H K : Hom A B} (maps : H.onSort = K.onSort) : H = K := by
  cases H
  cases K
  cases maps
  rfl

/-- Evaluate the identity sheaf carrier family as the identity on each test-algebra carrier. -/
private theorem eval_id (A : LocallyFreePolynomialModels X T) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (show CarrierMaps A A from fun _ => 𝟙 _).eval Y g = fun _ => _root_.id := by
  funext s x
  simp only [CarrierMaps.eval, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- Evaluation of composed sheaf carrier maps agrees with successive assignment transport. -/
private theorem eval_comp_assignment (H : CarrierMaps A B) (K : CarrierMaps B C)
    (Y : Scheme.{u}) (g : Y ⟶ X) {Γ : List T.signature.SortType}
    (xs : Assignment (A.str.toStructure Y g).carrier Γ) :
    xs.map (CarrierMaps.eval (A := A) (B := C) (fun s => H s ≫ K s) Y g) =
      (xs.map (H.eval Y g)).map (K.eval Y g) := by
  apply Assignment.ext
  intro s v
  simp only [Assignment.map_apply, CarrierMaps.eval,
    CategoryTheory.Functor.map_comp, Category.assoc]

/-- Literal identity sheaf maps preserve the original primitives, including empty inputs. -/
def id (A : LocallyFreePolynomialModels X T) : Hom A A where
  onSort _ := 𝟙 _
  total_comm Y g _ _ := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, eval_id, Assignment.map_id]
  quantity_comm Y g _ _ := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, eval_id, Assignment.map_id]

/-- Composition uses arbitrary actual sheaf maps with their original all-test equations. -/
def comp (H : Hom A B) (K : Hom B C) : Hom A C where
  onSort s := H.onSort s ≫ K.onSort s
  total_comm Y g f xs := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      H.total_comm, K.total_comm, eval_comp_assignment]
  quantity_comm Y g q xs := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      H.quantity_comm, K.quantity_comm, eval_comp_assignment]

/-- All original native structure-map fields follow from the same primitive equations. -/
def toStructureMap (H : Hom A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    StructureMap (A.str.toStructure Y g) (B.str.toStructure Y g) where
  onSort := H.onSort.eval Y g
  total_comm := H.total_comm Y g
  quantity_comm := H.quantity_comm Y g
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- Evaluation is the whole native model arrow between the independent Law-carrying endpoints. -/
def toNativeModelHom (H : Hom A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toModel Y g ⟶ B.toModel Y g := ObjectProperty.homMk (H.toStructureMap Y g)

/-- Native evaluation reads exactly the originally supplied raw module-sheaf map. -/
@[simp] theorem toNativeModelHom_apply (H : Hom A B) (Y : Scheme.{u}) (g : Y ⟶ X) (s) (x) :
    (H.toNativeModelHom Y g).hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map (H.onSort s) := rfl

end Hom

/-- Rank-labelled independent locally free models and every preserving sheaf map form a category. -/
instance category : Category (LocallyFreePolynomialModels X T) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp H := by apply Hom.ext; funext s; exact Category.id_comp _
  comp_id H := by apply Hom.ext; funext s; exact Category.comp_id _
  assoc H K L := by apply Hom.ext; funext s; exact Category.assoc _ _ _

/-- Identity has the original sheaf identity at every sort, independently of its rank label. -/
@[simp] theorem id_onSort (A : LocallyFreePolynomialModels X T) (s) :
    (𝟙 A : A ⟶ A).onSort s = 𝟙 (A.str.carrier s) := rfl

/-- Composition retains the entire rectangular composite sheaf map. -/
@[simp] theorem comp_onSort {A B C : LocallyFreePolynomialModels X T}
    (H : A ⟶ B) (K : B ⟶ C) (s) : (H ≫ K).onSort s = H.onSort s ≫ K.onSort s := rfl

/-- Read the actual sheaf carrier and arbitrary map at one original sort. -/
def carrier (s : T.signature.SortType) : LocallyFreePolynomialModels X T ⥤ X.Modules where
  obj A := A.str.carrier s
  map H := H.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The family of original carrier functors is jointly faithful. -/
theorem carrier_jointly_faithful {A B : LocallyFreePolynomialModels X T} {H K : A ⟶ B}
    (same : ∀ s, (carrier s).map H = (carrier s).map K) : H = K :=
  Hom.ext (funext same)

/-- Every original scheme-valued test gives the actual native model-evaluation functor. -/
def evaluate (Y : Scheme.{u}) (g : Y ⟶ X) : LocallyFreePolynomialModels X T ⥤ Model T where
  obj A := A.toModel Y g
  map H := H.toNativeModelHom Y g
  map_id A := by
    apply Model.hom_ext
    intro s x
    simp only [Hom.toNativeModelHom_apply, id_onSort, CategoryTheory.Functor.map_id,
      Category.comp_id, Model.id_apply]
  map_comp H K := by
    apply Model.hom_ext
    intro s x
    simp only [Hom.toNativeModelHom_apply, comp_onSort, CategoryTheory.Functor.map_comp,
      Model.comp_apply, Category.assoc]

/-- Forget only the separate degree proof, retaining the exact original structure, rank and Laws. -/
def ofBounded {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) : LocallyFreePolynomialModels X T :=
  ⟨rank, A.str, A.carrierRank, A.holds⟩

/-- The whole original native bounded model is unchanged under the degree-free embedding. -/
@[simp] theorem ofBounded_toModel {rank : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds T.signature} (A : SheafPolynomialModel X T rank d)
    (Y : Scheme.{u}) (g : Y ⟶ X) : (ofBounded A).toModel Y g = A.toModel Y g := rfl

/-- A separately proved bound returns the original bounded model type without changing any operation. -/
def toBounded (A : LocallyFreePolynomialModels X T) (d : SheafPolynomialDegreeBounds T.signature)
    (bounded : A.str.HasDegreeBounds d) : SheafPolynomialModel X T A.1 d :=
  ⟨A.str, A.2.property.1, bounded, A.2.property.2⟩

/-- Removing an independently supplied bound recovers the whole original degree-free object. -/
@[simp] theorem ofBounded_toBounded (A : LocallyFreePolynomialModels X T)
    (d : SheafPolynomialDegreeBounds T.signature) (bounded : A.str.HasDegreeBounds d) :
    ofBounded (A.toBounded d bounded) = A := by
  cases A
  rfl

/-- All heterogeneous bounded arrows correspond exactly to the same degree-free arrows. -/
def boundedHomEquiv {m n : T.signature.SortType → ℕ}
    {d e : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T m d) (B : SheafPolynomialModel X T n e) :
    SheafPolynomialHom A B ≃ (ofBounded A ⟶ ofBounded B) where
  toFun H := ⟨H.onSort, H.total_comm, H.quantity_comm⟩
  invFun H := ⟨H.onSort, H.total_comm, H.quantity_comm⟩
  left_inv H := by cases H; rfl
  right_inv H := by cases H; rfl

/-- The full bounded-arrow embedding retains the complete original raw sheaf family. -/
@[simp] theorem boundedHomEquiv_onSort {m n : T.signature.SortType → ℕ}
    {d e : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialHom A B) : (boundedHomEquiv A B H).onSort = H.onSort := rfl

/-- Both bounded and degree-free presentations evaluate to the same whole native arrow. -/
@[simp] theorem boundedHomEquiv_toNativeModelHom {m n : T.signature.SortType → ℕ}
    {d e : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialHom A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (boundedHomEquiv A B H).toNativeModelHom Y g = H.toNativeModelHom Y g := rfl

/-- The existing fixed-rank bounded category embeds with all its original arrows. -/
def boundedEmbedding (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    SheafPolynomialModel X T rank d ⥤ LocallyFreePolynomialModels X T where
  obj := ofBounded
  map {A B} := boundedHomEquiv A B
  map_id A := by apply Hom.ext; rfl
  map_comp H K := by apply Hom.ext; rfl

end LocallyFreePolynomialModels
end SHIGURE.PolynomialRealizations
