import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality

/-! # The fixed-theory category of independent polynomial sheaf models

## Implementation notes

The arrows are actual module-sheaf morphisms with the primitive preservation
equations on every test scheme. Their data contains neither a native model
arrow nor an equivalence witness. Native model evaluation is constructed from
these equations, retaining all noninvertible arrows. Rank and degree bounds
are object conditions; no extra degree condition is imposed on an arrow.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory
open SHIGURE.SemanticChanges

variable {X : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}

/-- Arbitrary linear sheaf arrows between independently ranked and bounded
models, preserving the original primitives on all tests. -/
structure SheafPolynomialHom
    {m n : T.signature.SortType → ℕ} {dA dB : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T m dA) (B : SheafPolynomialModel X T n dB) where
  /-- The independently supplied module-sheaf map at each original sort. -/
  onSort : SheafPolynomialCarrierMaps (Interpretation.identity T) A B
  /-- The original total-operation square on every test and typed assignment. -/
  total_comm (Y : Scheme.{u}) (g : Y ⟶ X) (f : T.signature.Total)
      (xs : Assignment (A.str.toStructure Y g).carrier (T.signature.totalArity f).inputs) :
    (A.str.toStructure Y g).total f xs ≫ (Scheme.Modules.pullback g).map (onSort _) =
      (B.str.toStructure Y g).total f (xs.map (onSort.eval Y g))
  /-- The original quantity square, using the declared quantity output sort. -/
  quantity_comm (Y : Scheme.{u}) (g : Y ⟶ X) (q : T.signature.Quantity)
      (xs : Assignment (A.str.toStructure Y g).carrier (T.signature.quantityArity q).inputs) :
    (A.str.toStructure Y g).quantity q xs ≫ (Scheme.Modules.pullback g).map (onSort _) =
      (B.str.toStructure Y g).quantity q (xs.map (onSort.eval Y g))

namespace SheafPolynomialHom
variable {aRank bRank cRank : T.signature.SortType → ℕ}
  {aBounds bBounds cBounds : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X T aRank aBounds}
  {B : SheafPolynomialModel X T bRank bBounds}
  {C : SheafPolynomialModel X T cRank cBounds}

/-- Preservation proofs are propositions, so the sheaf components determine the whole arrow. -/
@[ext] theorem ext {H K : SheafPolynomialHom A B} (h : H.onSort = K.onSort) : H = K := by
  cases H
  cases K
  cases h
  rfl

/-- Identity sheaf maps evaluate as identity functions on all module points. -/
private theorem eval_id (A : SheafPolynomialModel X T n d) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (show SheafPolynomialCarrierMaps (Interpretation.identity T) A A from fun _ => 𝟙 _).eval Y g =
      fun _ => _root_.id := by
  funext s x
  simp only [SheafPolynomialCarrierMaps.eval, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- Pullback evaluation composes the actual sheaf maps in their original order. -/
private theorem eval_comp_assignment
    (H : SheafPolynomialCarrierMaps (Interpretation.identity T) A B)
    (K : SheafPolynomialCarrierMaps (Interpretation.identity T) B C)
    (Y : Scheme.{u}) (g : Y ⟶ X) {Γ : List T.signature.SortType}
    (xs : Assignment (A.str.toStructure Y g).carrier Γ) :
    xs.map (SheafPolynomialCarrierMaps.eval (fun s => H s ≫ K s) Y g) =
      (xs.map (H.eval Y g)).map (K.eval Y g) := by
  apply Assignment.ext
  intro s v
  simp only [Assignment.map_apply, SheafPolynomialCarrierMaps.eval,
    CategoryTheory.Functor.map_comp, Category.assoc]

/-- Identity arrows preserve every total operation and quantity, including empty inputs. -/
def id (A : SheafPolynomialModel X T n d) : SheafPolynomialHom A A where
  onSort _ := 𝟙 _
  total_comm Y g _ _ := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, eval_id, Assignment.map_id]
  quantity_comm Y g _ _ := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, eval_id, Assignment.map_id]

/-- Compose arbitrary sheaf arrows using their primitive squares on each original test. -/
def comp (H : SheafPolynomialHom A B) (K : SheafPolynomialHom B C) : SheafPolynomialHom A C where
  onSort s := H.onSort s ≫ K.onSort s
  total_comm Y g f xs := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      H.total_comm, K.total_comm, eval_comp_assignment]
  quantity_comm Y g q xs := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      H.quantity_comm, K.quantity_comm, eval_comp_assignment]

/-- The primitive equations give an actual Part I structure map on every test scheme. -/
def toStructureMap (H : SheafPolynomialHom A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    StructureMap (A.str.toStructure Y g) (B.str.toStructure Y g) where
  onSort := H.onSort.eval Y g
  total_comm := H.total_comm Y g
  quantity_comm := H.quantity_comm Y g
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- The ordinary native model arrow retains both original Law-carrying endpoints. -/
def toNativeModelHom (H : SheafPolynomialHom A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toModel Y g ⟶ B.toModel Y g := ObjectProperty.homMk (H.toStructureMap Y g)

/-- Evaluation reads exactly the original pulled-back module-sheaf morphism. -/
@[simp] theorem toNativeModelHom_apply (H : SheafPolynomialHom A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) (s) (x : ModulePoint (A.str.carrier s) g) :
    (H.toNativeModelHom Y g).hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map (H.onSort s) := rfl

/-- Heterogeneous composition keeps the whole rectangular sheaf map at every sort. -/
@[simp] theorem comp_onSort (H : SheafPolynomialHom A B) (K : SheafPolynomialHom B C) (s) :
    (H.comp K).onSort s = H.onSort s ≫ K.onSort s := rfl

/-- Evaluation preserves the entire composite even when all three ranks and bounds differ. -/
theorem toNativeModelHom_comp (H : SheafPolynomialHom A B) (K : SheafPolynomialHom B C)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (H.comp K).toNativeModelHom Y g = H.toNativeModelHom Y g ≫ K.toNativeModelHom Y g := by
  apply Model.hom_ext
  intro s x
  simp only [toNativeModelHom_apply, Model.comp_apply, comp_onSort,
    CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]

end SheafPolynomialHom

/-- Independent fixed-theory models and all primitive-preserving linear sheaf arrows form a category. -/
instance sheafPolynomialModelCategory : Category (SheafPolynomialModel X T n d) where
  Hom := SheafPolynomialHom
  id := SheafPolynomialHom.id
  comp := SheafPolynomialHom.comp
  id_comp H := by apply SheafPolynomialHom.ext; funext s; exact Category.id_comp _
  comp_id H := by apply SheafPolynomialHom.ext; funext s; exact Category.comp_id _
  assoc H K L := by apply SheafPolynomialHom.ext; funext s; exact Category.assoc _ _ _

/-- Categorical identity is the actual identity sheaf morphism at every sort. -/
@[simp] theorem sheafPolynomial_id_onSort (A : SheafPolynomialModel X T n d) (s) :
    (𝟙 A : A ⟶ A).onSort s = 𝟙 (A.str.carrier s) := rfl

/-- Categorical composition retains the entire composite sheaf morphism at each sort. -/
@[simp] theorem sheafPolynomial_comp_onSort {A B C : SheafPolynomialModel X T n d}
    (H : A ⟶ B) (K : B ⟶ C) (s) :
    (H ≫ K).onSort s = H.onSort s ≫ K.onSort s := rfl

/-- Every original sort gives a functor to the actual scheme module-sheaf category. -/
def sheafPolynomialCarrier (s : T.signature.SortType) :
    SheafPolynomialModel X T n d ⥤ X.Modules where
  obj A := A.str.carrier s
  map H := H.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation is a functor to the actual Part I model category, for every original test scheme. -/
def sheafPolynomialEvaluation (Y : Scheme.{u}) (g : Y ⟶ X) :
    SheafPolynomialModel X T n d ⥤ Model T where
  obj A := A.toModel Y g
  map H := H.toNativeModelHom Y g
  map_id A := by
    apply Model.hom_ext
    intro s x
    simp only [SheafPolynomialHom.toNativeModelHom_apply, sheafPolynomial_id_onSort,
      CategoryTheory.Functor.map_id, Category.comp_id, Model.id_apply]
  map_comp H K := by
    apply Model.hom_ext
    intro s x
    simp only [SheafPolynomialHom.toNativeModelHom_apply, sheafPolynomial_comp_onSort,
      CategoryTheory.Functor.map_comp, Model.comp_apply, Category.assoc]

/-- Evaluation's map retains the complete native model arrow, including its Law endpoints. -/
theorem sheafPolynomialEvaluation_map {A B : SheafPolynomialModel X T n d}
    (H : A ⟶ B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (sheafPolynomialEvaluation Y g).map H = H.toNativeModelHom Y g := rfl

namespace SheafPolynomialHom
variable {aRank bRank : T.signature.SortType → ℕ}
  {aBounds bBounds : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X T aRank aBounds}
  {B : SheafPolynomialModel X T bRank bBounds}

omit [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] in
/-- Identity interpretation has the entire original native model as its reduct. -/
private theorem identityTarget (M : Model T) : (Interpretation.identity T).pullback.obj M = M :=
  congrArg (fun F : Model T ⥤ Model T => F.obj M) (Interpretation.pullback_identity T)

/-- Read an identity-interpretation graph change as an ordinary native model arrow. -/
private def identityChangeNativeHom
    (H : SheafPolynomialChange (Interpretation.identity T) A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) : A.toModel Y g ⟶ B.toModel Y g :=
  (H.toPrimitiveChange Y g).comparison.toModelHom ≫ eqToHom (identityTarget (B.toModel Y g))

/-- Transporting the identity reduct changes none of the original point functions. -/
private theorem identityChangeNativeHom_onSort
    (H : SheafPolynomialChange (Interpretation.identity T) A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (identityChangeNativeHom H Y g).hom.onSort = H.onSort.eval Y g := by
  funext s x
  rw [identityChangeNativeHom, Model.comp_apply, Model.eqToHom_apply]
  simp only [cast_eq]
  rfl

/-- The original all-test translated graph conditions imply the ordinary primitive squares. -/
def ofIdentityChange (H : SheafPolynomialChange (Interpretation.identity T) A B) :
    SheafPolynomialHom A B where
  onSort := H.onSort
  total_comm Y g f xs := by
    have h := (identityChangeNativeHom H Y g).hom.total_comm f xs
    rw [identityChangeNativeHom_onSort] at h
    exact h
  quantity_comm Y g q xs := by
    have h := (identityChangeNativeHom H Y g).hom.quantity_comm q xs
    rw [identityChangeNativeHom_onSort] at h
    exact h

/-- Ordinary primitive preservation recovers all the original identity-interpretation graphs. -/
def toIdentityChange (H : SheafPolynomialHom A B) :
    SheafPolynomialChange (Interpretation.identity T) A B where
  onSort := H.onSort
  preserves Y g := by
    let f : A.toModel Y g ⟶ (Interpretation.identity T).pullback.obj (B.toModel Y g) :=
      H.toNativeModelHom Y g ≫ eqToHom (identityTarget (B.toModel Y g)).symm
    have same : f.hom.onSort = H.onSort.eval Y g := by
      funext s x
      dsimp only [f]
      rw [Model.comp_apply, Model.eqToHom_apply]
      simp only [cast_eq]
      rfl
    exact same ▸ (PrimitiveModelMap.ofModelHom f).property

/-- Graph changes and ordinary primitive arrows retain exactly the same sheaf components. -/
def identityChangeEquiv :
    SheafPolynomialChange (Interpretation.identity T) A B ≃ SheafPolynomialHom A B where
  toFun := ofIdentityChange
  invFun := toIdentityChange
  left_inv H := by cases H; rfl
  right_inv H := by cases H; rfl

end SheafPolynomialHom

namespace SheafPolynomialBasicExamples
open ActualModelExamples

/-- The actual state collapse is a morphism of the fixed-theory sheaf model category. -/
def collapseHom (X : Scheme) : zeroModel X ⟶ zeroModel X :=
  SheafPolynomialHom.ofIdentityChange (collapseChange X)

/-- The positive noninvertible example retains the original collapse sheaf components. -/
@[simp] theorem collapseHom_onSort (X : Scheme) (s) :
    (collapseHom X).onSort s = collapseMaps X s := rfl

/-- The native arrow of the positive example reads every original point of every test. -/
theorem collapseHom_native_apply (X Y : Scheme) (g : Y ⟶ X) (s) (x) :
    ((collapseHom X).toNativeModelHom Y g).hom.onSort s x =
      (collapseMaps X).eval Y g s x := rfl

/-- The actual rectangular change inhabits the independently ranked whole Hom type. -/
def rectangularHom (X : Scheme) : SheafPolynomialHom (zeroModel X) (rectangularTarget X) :=
  SheafPolynomialHom.ofIdentityChange (rectangularChange X)

/-- The heterogeneous Hom retains the original rectangular state map and both shared identities. -/
@[simp] theorem rectangularHom_onSort (X : Scheme) (s) :
    (rectangularHom X).onSort s = rectangularMaps X s := rfl

/-- Its native model arrow retains the distinct endpoints and every actual test-point value. -/
theorem rectangularHom_native_apply (X Y : Scheme) (g : Y ⟶ X) (s) (x) :
    ((rectangularHom X).toNativeModelHom Y g).hom.onSort s x =
      (rectangularMaps X).eval Y g s x := rfl

end SheafPolynomialBasicExamples

namespace SheafPolynomialHom

variable {aRank bRank : T.signature.SortType → ℕ}
  {aBounds bBounds : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X T aRank aBounds}
  {B : SheafPolynomialModel X T bRank bBounds}

/-- Encoding a typed tuple commutes with the whole finite coproduct map,
including empty contexts and repeated occurrences of one sort. -/
private theorem inputPoint_symm_map {S : Type u} {E F : S → X.Modules}
    (H : ∀ s, E s ⟶ F s) (Γ : List S) {Y : Scheme.{u}} (g : Y ⟶ X)
    (xs : Assignment (fun s => ModulePoint (E s) g) Γ) :
    (polynomialInputPointEquiv E Γ g).symm xs ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap H Γ) =
      (polynomialInputPointEquiv F Γ g).symm
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (H s))) := by
  apply (polynomialInputPointEquiv F Γ g).injective
  rw [polynomialInputPointEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Every all-test total preservation equation is a whole square of the
independent natural maps, with the actual finite input module on its source. -/
theorem total_naturalMap_square (H : SheafPolynomialHom A B) (op : T.signature.Total) :
    (A.str.total op).comp (SheafNaturalMap.ofModuleHom (H.onSort _)) =
      (SheafNaturalMap.ofModuleHom
        (polynomialInputModuleMap H.onSort (T.signature.totalArity op).inputs)).comp
          (B.str.total op) := by
  apply SheafNaturalMap.ext
  intro Y g x
  change (A.str.total op).app Y g x ≫ (Scheme.Modules.pullback g).map (H.onSort _) =
    (B.str.total op).app Y g
      (x ≫ (Scheme.Modules.pullback g).map (polynomialInputModuleMap H.onSort _))
  have h := H.total_comm Y g op (polynomialInputPointEquiv A.str.carrier _ g x)
  change (A.str.total op).app Y g
      ((polynomialInputPointEquiv A.str.carrier _ g).symm
        (polynomialInputPointEquiv A.str.carrier _ g x)) ≫ _ =
    (B.str.total op).app Y g ((polynomialInputPointEquiv B.str.carrier _ g).symm _) at h
  have inputEq :
      x ≫ (Scheme.Modules.pullback g).map
        (polynomialInputModuleMap H.onSort (T.signature.totalArity op).inputs) =
      (polynomialInputPointEquiv B.str.carrier _ g).symm
        ((polynomialInputPointEquiv A.str.carrier _ g x).map (H.onSort.eval Y g)) := by
    simpa only [Equiv.symm_apply_apply] using
      inputPoint_symm_map (E := A.str.carrier) (F := B.str.carrier) H.onSort
        (T.signature.totalArity op).inputs g (polynomialInputPointEquiv A.str.carrier _ g x)
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (congrArg ((B.str.total op).app Y g) inputEq.symm)

/-- Every all-test quantity preservation equation retains the whole natural
map square at the original declared quantity output sort. -/
theorem quantity_naturalMap_square (H : SheafPolynomialHom A B) (q : T.signature.Quantity) :
    (A.str.quantity q).comp (SheafNaturalMap.ofModuleHom (H.onSort _)) =
      (SheafNaturalMap.ofModuleHom
        (polynomialInputModuleMap H.onSort (T.signature.quantityArity q).inputs)).comp
          (B.str.quantity q) := by
  apply SheafNaturalMap.ext
  intro Y g x
  change (A.str.quantity q).app Y g x ≫ (Scheme.Modules.pullback g).map (H.onSort _) =
    (B.str.quantity q).app Y g
      (x ≫ (Scheme.Modules.pullback g).map (polynomialInputModuleMap H.onSort _))
  have h := H.quantity_comm Y g q (polynomialInputPointEquiv A.str.carrier _ g x)
  change (A.str.quantity q).app Y g
      ((polynomialInputPointEquiv A.str.carrier _ g).symm
        (polynomialInputPointEquiv A.str.carrier _ g x)) ≫ _ =
    (B.str.quantity q).app Y g ((polynomialInputPointEquiv B.str.carrier _ g).symm _) at h
  have inputEq :
      x ≫ (Scheme.Modules.pullback g).map
        (polynomialInputModuleMap H.onSort (T.signature.quantityArity q).inputs) =
      (polynomialInputPointEquiv B.str.carrier _ g).symm
        ((polynomialInputPointEquiv A.str.carrier _ g x).map (H.onSort.eval Y g)) := by
    simpa only [Equiv.symm_apply_apply] using
      inputPoint_symm_map (E := A.str.carrier) (F := B.str.carrier) H.onSort
        (T.signature.quantityArity q).inputs g (polynomialInputPointEquiv A.str.carrier _ g x)
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (congrArg ((B.str.quantity q).app Y g) inputEq.symm)

/-- Whole squares of the independently supplied primitive natural maps
construct an actual Hom with precisely the original raw sheaf components. -/
def ofPrimitiveSquares (H : SheafPolynomialCarrierMaps (Interpretation.identity T) A B)
    (totals : ∀ op, (A.str.total op).comp (SheafNaturalMap.ofModuleHom (H _)) =
      (SheafNaturalMap.ofModuleHom
        (polynomialInputModuleMap H (T.signature.totalArity op).inputs)).comp (B.str.total op))
    (quantities : ∀ q, (A.str.quantity q).comp (SheafNaturalMap.ofModuleHom (H _)) =
      (SheafNaturalMap.ofModuleHom
        (polynomialInputModuleMap H (T.signature.quantityArity q).inputs)).comp (B.str.quantity q)) :
    SheafPolynomialHom A B where
  onSort := H
  total_comm Y g op xs := by
    have h := congrArg (fun η => η.app Y g
      ((polynomialInputPointEquiv A.str.carrier _ g).symm xs)) (totals op)
    change (A.str.total op).app Y g ((polynomialInputPointEquiv A.str.carrier _ g).symm xs) ≫ _ =
      (B.str.total op).app Y g
        (((polynomialInputPointEquiv A.str.carrier _ g).symm xs) ≫
          (Scheme.Modules.pullback g).map (polynomialInputModuleMap H _)) at h
    rw [inputPoint_symm_map] at h
    exact h
  quantity_comm Y g q xs := by
    have h := congrArg (fun η => η.app Y g
      ((polynomialInputPointEquiv A.str.carrier _ g).symm xs)) (quantities q)
    change (A.str.quantity q).app Y g ((polynomialInputPointEquiv A.str.carrier _ g).symm xs) ≫ _ =
      (B.str.quantity q).app Y g
        (((polynomialInputPointEquiv A.str.carrier _ g).symm xs) ≫
          (Scheme.Modules.pullback g).map (polynomialInputModuleMap H _)) at h
    rw [inputPoint_symm_map] at h
    exact h

/-- The inverse construction reads the entire original sheaf morphism at each sort. -/
@[simp] theorem ofPrimitiveSquares_onSort
    (H : SheafPolynomialCarrierMaps (Interpretation.identity T) A B) (totals quantities) (s) :
    (ofPrimitiveSquares H totals quantities).onSort s = H s := rfl

/-- Reading both whole primitive squares and reconstructing recovers the complete original Hom. -/
@[simp] theorem ofPrimitiveSquares_roundtrip (H : SheafPolynomialHom A B) :
    ofPrimitiveSquares H.onSort H.total_naturalMap_square H.quantity_naturalMap_square = H := by
  apply ext
  rfl

end SheafPolynomialHom
end SHIGURE.PolynomialRealizations
