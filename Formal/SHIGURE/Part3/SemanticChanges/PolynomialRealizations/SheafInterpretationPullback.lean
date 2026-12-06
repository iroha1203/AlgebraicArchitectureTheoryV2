import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LocallyFreePolynomialModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTestNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialTheorySemantics
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonEquivalence

/-! # All typed interpretations on the independent locally free model category

Every operation is read from the original Part I model pullback on every
test scheme. Its native arrows supply all test naturality and primitive
preservation. Degree bounds remain separate. The original arbitrary
interpreted changes correspond to all arrows into this actual pullback,
retaining their entire natural linear or module-sheaf families.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SemanticChanges

namespace SheafPolynomialStructure

variable {X : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The original typed term evaluator supplies an independent natural map on all actual tests. -/
def termNaturalMap (A : SheafPolynomialStructure X sig)
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s) :
    SheafNaturalMap (polynomialInputModule A.carrier Γ) (A.carrier s) where
  app Y g x := t.totalValue (A.toStructure Y g) (polynomialInputPointEquiv A.carrier Γ g x)
  naturality g f x := by
    rw [A.term_totalValue_test_naturality, polynomialInputPointEquiv_pullback]
    rfl

/-- This is the original total evaluator, including repeated positions, empty inputs and strict bindings. -/
@[simp] theorem termNaturalMap_app (A : SheafPolynomialStructure X sig)
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (Y : Scheme.{u}) (g : Y ⟶ X) (x) :
    (A.termNaturalMap t).app Y g x =
      t.totalValue (A.toStructure Y g) (polynomialInputPointEquiv A.carrier Γ g x) := rfl

end SheafPolynomialStructure

namespace LocallyFreePolynomialModels

variable {X : Scheme.{u}} {S T V : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]

/-- Equality transport retains the canonical actual carrier equality map. -/
theorem eqToHom_onSort {A B : LocallyFreePolynomialModels X T} (same : A = B) (s) :
    (eqToHom same).onSort s = eqToHom (congrArg (fun C => C.str.carrier s) same) := by
  cases same
  rfl

/-- Whole native evaluations determine the independent sheaf structure once its actual carriers agree. -/
theorem str_eq_of_toModel_eq {A B : LocallyFreePolynomialModels X T}
    (carriers : A.str.carrier = B.str.carrier)
    (models : ∀ (Y : Scheme.{u}) (g : Y ⟶ X), A.toModel Y g = B.toModel Y g) : A.str = B.str := by
  rcases A with ⟨arank, ⟨⟨E, aTotal, aq⟩, aRank, aHolds⟩⟩
  rcases B with ⟨brank, ⟨⟨F, bt, bq⟩, bRank, bHolds⟩⟩
  change E = F at carriers
  cases carriers
  apply SheafPolynomialStructure.ext
    (A := ⟨E, aTotal, aq⟩) (B := ⟨E, bt, bq⟩) rfl
  · apply heq_of_eq
    funext f
    apply SheafNaturalMap.ext
    intro Y g x
    have same : HEq
        (toModel (⟨arank, ⟨⟨E, aTotal, aq⟩, aRank, aHolds⟩⟩ : LocallyFreePolynomialModels X T) Y g).obj.total
        (toModel (⟨brank, ⟨⟨E, bt, bq⟩, bRank, bHolds⟩⟩ : LocallyFreePolynomialModels X T) Y g).obj.total := congr_arg_heq (fun M : Model T => M.obj.total) (models Y g)
    have value := congrFun (congrFun (eq_of_heq same) f)
      (polynomialInputPointEquiv E (T.signature.totalArity f).inputs g x)
    change (aTotal f).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) =
      (bt f).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) at value
    simpa only [Equiv.symm_apply_apply] using value
  · apply heq_of_eq
    funext q
    apply SheafNaturalMap.ext
    intro Y g x
    have same : HEq
        (toModel (⟨arank, ⟨⟨E, aTotal, aq⟩, aRank, aHolds⟩⟩ : LocallyFreePolynomialModels X T) Y g).obj.quantity
        (toModel (⟨brank, ⟨⟨E, bt, bq⟩, bRank, bHolds⟩⟩ : LocallyFreePolynomialModels X T) Y g).obj.quantity := congr_arg_heq (fun M : Model T => M.obj.quantity) (models Y g)
    have value := congrFun (congrFun (eq_of_heq same) q)
      (polynomialInputPointEquiv E (T.signature.quantityArity q).inputs g x)
    change (aq q).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) =
      (bq q).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) at value
    simpa only [Equiv.symm_apply_apply] using value

/-- Actual rank labels and actual structures determine the whole independent model. -/
theorem object_ext {A B : LocallyFreePolynomialModels X T}
    (ranks : A.1 = B.1) (structures : A.str = B.str) : A = B := by
  rcases A with ⟨rank, A⟩
  rcases B with ⟨rank', B⟩
  cases ranks
  exact congrArg (fun C => (⟨rank, C⟩ : LocallyFreePolynomialModels X T)) (Subtype.ext structures)

/-- Every original test morphism supplies the actual native model arrow. -/
def testModelHom (A : LocallyFreePolynomialModels X T)
    {Y Z : Scheme.{u}} (g : Y ⟶ X) (f : Z ⟶ Y) :
    A.toModel Y g ⟶ A.toModel Z (f ≫ g) := ObjectProperty.homMk (A.str.testStructureMap g f)

/-- Native interpretation operations on the true source input module, with all original positions. -/
def interpretationStructure (i : Interpretation S T) (A : LocallyFreePolynomialModels X T) :
    SheafPolynomialStructure X S.signature where
  carrier s := A.str.carrier (i.onSort s)
  total f :=
    { app := fun Y g x => (i.pullback.obj (A.toModel Y g)).obj.total f
        (polynomialInputPointEquiv (fun s => A.str.carrier (i.onSort s)) _ g x)
      naturality := fun g h x => by
        have square := (i.pullback.map (A.testModelHom g h)).hom.total_comm f
          (polynomialInputPointEquiv (fun s => A.str.carrier (i.onSort s)) _ g x)
        rw [polynomialInputPointEquiv_pullback]
        exact square }
  quantity q :=
    { app := fun Y g x => (i.pullback.obj (A.toModel Y g)).obj.quantity q
        (polynomialInputPointEquiv (fun s => A.str.carrier (i.onSort s)) _ g x)
      naturality := fun g h x => by
        have square := (i.pullback.map (A.testModelHom g h)).hom.quantity_comm q
          (polynomialInputPointEquiv (fun s => A.str.carrier (i.onSort s)) _ g x)
        rw [polynomialInputPointEquiv_pullback]
        exact square }

/-- Every original test recovers the entire actual Part I interpretation structure. -/
theorem interpretationStructure_toStructure (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (A.interpretationStructure i).toStructure Y g = (i.pullback.obj (A.toModel Y g)).obj := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext f xs
    change (i.pullback.obj (A.toModel Y g)).obj.total f
      (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm xs)) = _
    rw [Equiv.apply_symm_apply]
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs
    change (i.pullback.obj (A.toModel Y g)).obj.quantity q
      (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm xs)) = _
    rw [Equiv.apply_symm_apply]

/-- Native total readout on the fixed actual carrier family. -/
theorem interpretationStructure_total (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) (f : S.signature.Total) (xs) :
    ((A.interpretationStructure i).toStructure Y g).total f xs =
      (i.pullback.obj (A.toModel Y g)).obj.total f xs := by
  change (i.pullback.obj (A.toModel Y g)).obj.total f
    (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm xs)) = _
  rw [Equiv.apply_symm_apply]

/-- Native quantity readout on the fixed actual carrier family. -/
theorem interpretationStructure_quantity (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) (q : S.signature.Quantity) (xs) :
    ((A.interpretationStructure i).toStructure Y g).quantity q xs =
      (i.pullback.obj (A.toModel Y g)).obj.quantity q xs := by
  change (i.pullback.obj (A.toModel Y g)).obj.quantity q
    (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm xs)) = _
  rw [Equiv.apply_symm_apply]

/-- Arbitrary typed interpretations preserve local freeness and all original Laws without choosing bounds. -/
def interpretationPullback (i : Interpretation S T) (A : LocallyFreePolynomialModels X T) :
    LocallyFreePolynomialModels X S :=
  ⟨A.1 ∘ i.onSort, A.interpretationStructure i, (fun s => A.2.property.1 (i.onSort s)),
    fun Y g => by
      rw [A.interpretationStructure_toStructure i Y g]
      exact (i.pullback.obj (A.toModel Y g)).property⟩

/-- Pullback retains the whole original Law-carrying native model on every test. -/
theorem interpretationPullback_toModel (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (A.interpretationPullback i).toModel Y g = i.pullback.obj (A.toModel Y g) := by
  apply ObjectProperty.FullSubcategory.ext
  exact A.interpretationStructure_toStructure i Y g

/-- Model equality transports the whole original term evaluator as a dependent function. -/
private theorem modelTermValue_heq {U : Theory.{u}} [IsEmpty U.signature.Partial]
    {M N : Model U} (same : M = N) {Γ : List U.signature.SortType} {s : U.signature.SortType}
    (t : Term U.signature Γ s) : HEq (t.totalValue M.obj) (t.totalValue N.obj) := by
  cases same
  rfl

/-- Every original source term, including local binding, reads its actual translated term on every test. -/
theorem interpretationPullback_term_value (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (t : Term S.signature Γ s)
    (xs : Assignment (fun s => ModulePoint (A.str.carrier (i.onSort s)) g) Γ) :
    t.totalValue ((A.interpretationPullback i).str.toStructure Y g) xs =
      (i.translation.term t).totalValue (A.str.toStructure Y g) (xs.mapSorts i.onSort) := by
  have valuesHEq : HEq (t.totalValue ((A.interpretationPullback i).toModel Y g).obj)
      (t.totalValue (i.pullback.obj (A.toModel Y g)).obj) :=
    modelTermValue_heq (M := (A.interpretationPullback i).toModel Y g)
      (N := i.pullback.obj (A.toModel Y g)) (A.interpretationPullback_toModel i Y g) t
  exact (congrFun (eq_of_heq valuesHEq) xs).trans
    (i.totalValue_pullback (A.toModel Y g).obj (A.toModel Y g).property t xs)

/-- Arbitrary total replacement terms keep every original input position, even when the sort map merges sorts. -/
theorem interpretationPullback_total_value (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) (f : S.signature.Total)
    (xs : Assignment (fun s => ModulePoint (A.str.carrier (i.onSort s)) g)
      (S.signature.totalArity f).inputs) :
    ((A.interpretationPullback i).str.toStructure Y g).total f xs =
      (i.translation.operation (.total f)).totalValue (A.str.toStructure Y g) (xs.mapSorts i.onSort) := by
  change (i.pullback.obj (A.toModel Y g)).obj.total f
      (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm xs)) = _
  rw [Equiv.apply_symm_apply]
  exact (Structure.graph_total_iff (i.pullback.obj (A.toModel Y g)).obj f xs
    ((i.translation.operation (.total f)).totalValue (A.toModel Y g).obj (xs.mapSorts i.onSort))).1
    ((i.pullback_graph_iff (A.toModel Y g).obj (A.toModel Y g).property (.total f) xs _).2
      (Term.evaluates_totalValue (A.toModel Y g).obj (i.translation.operation (.total f)) _))

/-- Marked quantities use their own original replacement terms and their specified output sort. -/
theorem interpretationPullback_quantity_value (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (Y : Scheme.{u}) (g : Y ⟶ X) (q : S.signature.Quantity)
    (xs : Assignment (fun s => ModulePoint (A.str.carrier (i.onSort s)) g)
      (S.signature.quantityArity q).inputs) :
    ((A.interpretationPullback i).str.toStructure Y g).quantity q xs =
      (i.translation.operation (.quantity q)).totalValue (A.str.toStructure Y g) (xs.mapSorts i.onSort) := by
  change (i.pullback.obj (A.toModel Y g)).obj.quantity q
      (polynomialInputPointEquiv _ _ g ((polynomialInputPointEquiv _ _ g).symm xs)) = _
  rw [Equiv.apply_symm_apply]
  exact (Structure.graph_quantity_iff (i.pullback.obj (A.toModel Y g)).obj q xs
    ((i.translation.operation (.quantity q)).totalValue (A.toModel Y g).obj (xs.mapSorts i.onSort))).1
    ((i.pullback_graph_iff (A.toModel Y g).obj (A.toModel Y g).property (.quantity q) xs _).2
      (Term.evaluates_totalValue (A.toModel Y g).obj (i.translation.operation (.quantity q)) _))

/-- Construct an actual preserving sheaf arrow from native arrows with the given original raw components. -/
def Hom.ofNative {A B : LocallyFreePolynomialModels X T} (H : CarrierMaps A B)
    (maps : ∀ (Y : Scheme.{u}) (g : Y ⟶ X), A.toModel Y g ⟶ B.toModel Y g)
    (values : ∀ (Y : Scheme.{u}) (g : Y ⟶ X) s x,
      (maps Y g).hom.onSort s x = H.eval Y g s x) : Hom A B where
  onSort := H
  total_comm Y g f xs := by
    have square := (maps Y g).hom.total_comm f xs
    have same : (maps Y g).hom.onSort = H.eval Y g := funext (fun s => funext (values Y g s))
    simpa only [same] using square
  quantity_comm Y g q xs := by
    have square := (maps Y g).hom.quantity_comm q xs
    have same : (maps Y g).hom.onSort = H.eval Y g := funext (fun s => funext (values Y g s))
    simpa only [same] using square

/-- Every independent sheaf arrow is pulled at its original translated sort. -/
def interpretationPullbackHom (i : Interpretation S T) {A B : LocallyFreePolynomialModels X T}
    (H : A ⟶ B) : A.interpretationPullback i ⟶ B.interpretationPullback i where
  onSort s := H.onSort (i.onSort s)
  total_comm Y g f xs := by
    change ((A.interpretationStructure i).toStructure Y g).total f xs ≫
        (Scheme.Modules.pullback g).map (H.onSort (i.onSort (S.signature.totalArity f).output)) =
      ((B.interpretationStructure i).toStructure Y g).total f _
    rw [interpretationStructure_total, interpretationStructure_total]
    exact (i.pullback.map (H.toNativeModelHom Y g)).hom.total_comm f xs
  quantity_comm Y g q xs := by
    change ((A.interpretationStructure i).toStructure Y g).quantity q xs ≫
        (Scheme.Modules.pullback g).map (H.onSort (i.onSort (S.signature.quantityArity q).output)) =
      ((B.interpretationStructure i).toStructure Y g).quantity q _
    rw [interpretationStructure_quantity, interpretationStructure_quantity]
    exact (i.pullback.map (H.toNativeModelHom Y g)).hom.quantity_comm q xs

/-- General theory interpretation acts on every independent object and every rectangular arrow. -/
def interpretationPullbackFunctor (i : Interpretation S T) :
    LocallyFreePolynomialModels X T ⥤ LocallyFreePolynomialModels X S where
  obj := interpretationPullback i
  map := interpretationPullbackHom i
  map_id A := by apply Hom.ext; rfl
  map_comp H K := by apply Hom.ext; rfl

/-- Every map retains the entire original sheaf component at the translated sort. -/
@[simp] theorem interpretationPullbackFunctor_map_onSort (i : Interpretation S T)
    {A B : LocallyFreePolynomialModels X T} (H : A ⟶ B) (s) :
    ((interpretationPullbackFunctor i).map H).onSort s = H.onSort (i.onSort s) := rfl

/-- Full native evaluation commutes with the actual model pullback, including all arrows. -/
theorem interpretationPullbackFunctor_evaluate (i : Interpretation S T)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    interpretationPullbackFunctor (X := X) i ⋙ evaluate Y g = evaluate Y g ⋙ i.pullback := by
  refine CategoryTheory.Functor.ext (fun A => A.interpretationPullback_toModel i Y g) ?_
  intro A B H
  apply Model.hom_ext
  intro s x
  simp only [Functor.comp_map, Model.comp_apply, Model.eqToHom_apply,
    Interpretation.pullback_map_apply]
  rfl

/-- Identity interpretation changes neither the independent structure nor its rank label. -/
theorem interpretationPullback_identity (A : LocallyFreePolynomialModels X T) :
    A.interpretationPullback (Interpretation.identity T) = A := by
  apply object_ext (A := A.interpretationPullback (Interpretation.identity T)) (B := A) rfl
  apply str_eq_of_toModel_eq
    (A := A.interpretationPullback (Interpretation.identity T)) (B := A) rfl
  intro Y g
  rw [interpretationPullback_toModel]
  exact congrArg (fun F : Model T ⥤ Model T => F.obj (A.toModel Y g))
    (Interpretation.pullback_identity T)

/-- Composite interpretations retain the original whole model with its correctly reindexed rank. -/
theorem interpretationPullback_comp (v : Interpretation T V) (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X V) :
    A.interpretationPullback (v.comp i) = (A.interpretationPullback v).interpretationPullback i := by
  apply object_ext (A := A.interpretationPullback (v.comp i))
    (B := (A.interpretationPullback v).interpretationPullback i) rfl
  apply str_eq_of_toModel_eq (A := A.interpretationPullback (v.comp i))
    (B := (A.interpretationPullback v).interpretationPullback i) rfl
  intro Y g
  rw [interpretationPullback_toModel, interpretationPullback_toModel, interpretationPullback_toModel]
  exact congrArg (fun F : Model V ⥤ Model S => F.obj (A.toModel Y g)) (Interpretation.pullback_comp v i)

/-- Identity acts as the actual identity functor on every semantic arrow. -/
theorem interpretationPullbackFunctor_identity :
    interpretationPullbackFunctor (X := X) (Interpretation.identity T) = 𝟭 (LocallyFreePolynomialModels X T) := by
  refine CategoryTheory.Functor.ext interpretationPullback_identity ?_
  intro A B H
  apply Hom.ext
  funext s
  simp only [Functor.id_map, comp_onSort, eqToHom_onSort,
    interpretationPullbackFunctor_map_onSort]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change H.onSort ((Interpretation.identity T).onSort s) = H.onSort s
  rfl

/-- The whole functors compose in the native contravariant order. -/
theorem interpretationPullbackFunctor_comp (v : Interpretation T V) (i : Interpretation S T) :
    interpretationPullbackFunctor (X := X) (v.comp i) =
      interpretationPullbackFunctor v ⋙ interpretationPullbackFunctor i := by
  refine CategoryTheory.Functor.ext (interpretationPullback_comp v i) ?_
  intro A B H
  apply Hom.ext
  funext s
  simp only [Functor.comp_map, comp_onSort, eqToHom_onSort,
    interpretationPullbackFunctor_map_onSort]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change H.onSort ((v.comp i).onSort s) = H.onSort (v.onSort (i.onSort s))
  rfl

/-- Derivably equivalent interpretations have the same entire independent model and arrow action. -/
theorem interpretationPullbackFunctor_equivalent {i l : Interpretation S T} (same : i.Equivalent l) :
    interpretationPullbackFunctor (X := X) i = interpretationPullbackFunctor l := by
  have sorts := same.onSort_eq
  rcases i with ⟨f, it, itot, iq, ipd, idp, il⟩
  rcases l with ⟨g, lt, ltot, lq, lpd, ldp, ll⟩
  cases sorts
  let left : Interpretation S T := ⟨f, it, itot, iq, ipd, idp, il⟩
  let right : Interpretation S T := ⟨f, lt, ltot, lq, lpd, ldp, ll⟩
  have native : left.pullback = right.pullback := Interpretation.pullback_eq_of_equivalent same
  have objects (A : LocallyFreePolynomialModels X T) :
      A.interpretationPullback left = A.interpretationPullback right := by
    apply object_ext (A := A.interpretationPullback left) (B := A.interpretationPullback right) rfl
    apply str_eq_of_toModel_eq (A := A.interpretationPullback left)
      (B := A.interpretationPullback right) rfl
    intro Y g
    rw [interpretationPullback_toModel, interpretationPullback_toModel, native]
  change interpretationPullbackFunctor left = interpretationPullbackFunctor right
  refine CategoryTheory.Functor.ext objects ?_
  intro A B H
  apply Hom.ext
  funext s
  simp only [comp_onSort, eqToHom_onSort, interpretationPullbackFunctor_map_onSort]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change H.onSort (left.onSort s) = H.onSort (right.onSort s)
  rfl

/-- Native interpreted arrows with an independently supplied raw sheaf family produce all pullback Homs. -/
def interpretedHomOfNative (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T)
    (H : ∀ s, A.str.carrier s ⟶ B.str.carrier (i.onSort s))
    (maps : ∀ (Y : Scheme.{u}) (g : Y ⟶ X), A.toModel Y g ⟶ i.pullback.obj (B.toModel Y g))
    (values : ∀ (Y : Scheme.{u}) (g : Y ⟶ X) s x,
      (maps Y g).hom.onSort s x = x ≫ (Scheme.Modules.pullback g).map (H s)) :
    A ⟶ B.interpretationPullback i where
  onSort := H
  total_comm Y g f xs := by
    change (A.str.toStructure Y g).total f xs ≫ (Scheme.Modules.pullback g).map (H _) =
      ((B.interpretationStructure i).toStructure Y g).total f _
    rw [interpretationStructure_total]
    have square := (maps Y g).hom.total_comm f xs
    have same : (maps Y g).hom.onSort = fun s x => x ≫ (Scheme.Modules.pullback g).map (H s) :=
      funext (fun s => funext (values Y g s))
    simpa only [same] using square
  quantity_comm Y g q xs := by
    change (A.str.toStructure Y g).quantity q xs ≫ (Scheme.Modules.pullback g).map (H _) =
      ((B.interpretationStructure i).toStructure Y g).quantity q _
    rw [interpretationStructure_quantity]
    have square := (maps Y g).hom.quantity_comm q xs
    have same : (maps Y g).hom.onSort = fun s x => x ≫ (Scheme.Modules.pullback g).map (H s) :=
      funext (fun s => funext (values Y g s))
    simpa only [same] using square

/-- Read any pullback Hom as the whole native interpreted arrow, retaining its raw sheaf maps. -/
def interpretedNativeHom (i : Interpretation S T)
    {A : LocallyFreePolynomialModels X S} {B : LocallyFreePolynomialModels X T}
    (H : A ⟶ B.interpretationPullback i) (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toModel Y g ⟶ i.pullback.obj (B.toModel Y g) := ObjectProperty.homMk
  { onSort := H.onSort.eval Y g
    total_comm := fun f xs => by
      have square := H.total_comm Y g f xs
      change (A.str.toStructure Y g).total f xs ≫ (Scheme.Modules.pullback g).map (H.onSort _) =
        ((B.interpretationStructure i).toStructure Y g).total f _ at square
      rw [interpretationStructure_total] at square
      exact square
    quantity_comm := fun q xs => by
      have square := H.quantity_comm Y g q xs
      change (A.str.toStructure Y g).quantity q xs ≫ (Scheme.Modules.pullback g).map (H.onSort _) =
        ((B.interpretationStructure i).toStructure Y g).quantity q _ at square
      rw [interpretationStructure_quantity] at square
      exact square
    relation_mem := fun r => isEmptyElim r
    partial_mem := fun p => isEmptyElim p
    partial_comm := fun p => isEmptyElim p }

/-- An original arbitrary interpreted bounded change is exactly an arrow into the unrestricted pullback.
Its target needs no degree-preservation certificate. All raw sheaf maps survive both directions. -/
def boundedChangeHomEquiv {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (i : Interpretation S T) (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e) :
    SheafPolynomialChange i A B ≃ (ofBounded A ⟶ (ofBounded B).interpretationPullback i) where
  toFun H := interpretedHomOfNative i (ofBounded A) (ofBounded B) H.onSort
    (fun Y g => (H.toPrimitiveChange Y g).comparison.toModelHom)
    (fun _ _ _ _ => rfl)
  invFun H :=
    { onSort := H.onSort
      preserves := fun Y g => (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
        ⟨interpretedNativeHom i H Y g, fun _ _ => rfl⟩ }
  left_inv H := by cases H; rfl
  right_inv H := by apply Hom.ext; rfl

/-- The arbitrary-interpretation equivalence retains every original actual module-sheaf map. -/
@[simp] theorem boundedChangeHomEquiv_onSort {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (i : Interpretation S T) (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialChange i A B) : (boundedChangeHomEquiv i A B H).onSort = H.onSort := rfl

/-- The inverse retains the same whole raw module-sheaf family. -/
@[simp] theorem boundedChangeHomEquiv_symm_onSort
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (i : Interpretation S T) (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (H : ofBounded A ⟶ (ofBounded B).interpretationPullback i) :
    ((boundedChangeHomEquiv i A B).symm H).onSort = H.onSort := rfl

/-- The complete all-test native readout is the existing fixed-interpretation model-Hom equivalence. -/
theorem boundedChangeHomEquiv_native {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (i : Interpretation S T) (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialChange i A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (boundedChangeHomEquiv i A B H).toNativeModelHom Y g ≫
        eqToHom ((ofBounded B).interpretationPullback_toModel i Y g) =
      PrimitiveModelMap.modelHomEquiv i (A.toModel Y g) (B.toModel Y g)
        (H.toPrimitiveChange Y g).comparison := by
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, Model.eqToHom_apply, Hom.toNativeModelHom_apply,
    PrimitiveModelMap.modelHomEquiv_apply]
  rfl

/-- The existing fixed-interpretation comma-core equivalence reads the same entire native arrow. -/
theorem boundedChangeHomEquiv_commaCore
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (i : Interpretation S T) (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialChange i A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (((primitiveComparisonEquivalence i).functor.obj (H.toPrimitiveChange Y g)).of).hom =
      (boundedChangeHomEquiv i A B H).toNativeModelHom Y g ≫
        eqToHom ((ofBounded B).interpretationPullback_toModel i Y g) :=
  (boundedChangeHomEquiv_native i A B H Y g).symm

namespace PolynomialTheory

variable {P Q W : PolynomialRealizations.PolynomialTheory.{u}}

/-- The action descends to the original Part I theory quotient. -/
def modelPullback (f : P ⟶ Q) : LocallyFreePolynomialModels X Q.obj ⥤ LocallyFreePolynomialModels X P.obj :=
  Quotient.liftOn f.hom (fun i => interpretationPullbackFunctor i)
    (fun _ _ same => interpretationPullbackFunctor_equivalent same)

/-- Raw representatives are the original unrestricted typed interpretation pullbacks. -/
@[simp] theorem modelPullback_representative (i : Interpretation P.obj Q.obj) :
    modelPullback (X := X) (ObjectProperty.homMk (Theory.ofInterpretation i) : P ⟶ Q) =
      interpretationPullbackFunctor i := rfl

/-- The actual quotient identity fixes all semantic objects and maps. -/
@[simp] theorem modelPullback_id (P : PolynomialRealizations.PolynomialTheory.{u}) :
    modelPullback (X := X) (𝟙 P) = 𝟭 (LocallyFreePolynomialModels X P.obj) :=
  interpretationPullbackFunctor_identity

/-- The actual quotient composition retains the native contravariant functor order. -/
theorem modelPullback_comp (f : P ⟶ Q) (g : Q ⟶ W) :
    modelPullback (X := X) (f ≫ g) = modelPullback g ⋙ modelPullback f := by
  exact Quotient.inductionOn₂
    (motive := fun (a : P.obj ⟶ Q.obj) (b : Q.obj ⟶ W.obj) =>
      modelPullback (X := X) (ObjectProperty.homMk (a ≫ b) : P ⟶ W) =
        modelPullback (ObjectProperty.homMk b : Q ⟶ W) ⋙
          modelPullback (ObjectProperty.homMk a : P ⟶ Q))
    f.hom g.hom (fun i v => interpretationPullbackFunctor_comp v i)

/-- The scheme-fixed theory row contains all independent locally free models and all linear arrows. -/
def modelSemantics (X : Scheme.{u}) : PolynomialRealizations.PolynomialTheory.{u}ᵒᵖ ⥤ Cat.{u,u+1} where
  obj T := Cat.of (LocallyFreePolynomialModels X T.unop.obj)
  map f := (modelPullback f.unop).toCatHom
  map_id P := Cat.ext (modelPullback_id P.unop)
  map_comp f g := Cat.ext (modelPullback_comp g.unop f.unop)

end PolynomialTheory
end LocallyFreePolynomialModels

section NaturalChangeHoms

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}

/-- Every original all-algebra natural linear interpreted change is exactly a Hom into the actual pullback. -/
def naturalChangeHomEquiv (i : Interpretation S T) (A : NaturalModel R S m) (B : NaturalModel R T n) :
    NaturalLinearPrimitiveChange i A B ≃
      ((⟨m, A⟩ : NaturalModels R S) ⟶ (interpretationPullbackFunctor i).obj ⟨n, B⟩) where
  toFun H := NaturalModels.homOfNative H.val
    (fun K _ _ => H.toModelHom K ≫ eqToHom (B.interpretationPullback_evaluate i K).symm)
    (fun K _ _ s x => by
      simp only [Model.comp_apply, Model.eqToHom_apply, NaturalLinearPrimitiveChange.toModelHom_apply]
      rfl)
  invFun H := ⟨H.val, fun K _ _ => (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    ⟨H.realModelHom K ≫ eqToHom (B.interpretationPullback_evaluate i K),
      fun s x => by
        simp only [Model.comp_apply, Model.eqToHom_apply, NaturalLinearPrimitiveChange.realModelHom_apply]
        rfl⟩⟩
  left_inv H := Subtype.ext rfl
  right_inv H := Subtype.ext rfl

/-- Both directions keep the whole independent natural linear family, on all algebras. -/
@[simp] theorem naturalChangeHomEquiv_val (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) (H : NaturalLinearPrimitiveChange i A B) :
    (naturalChangeHomEquiv i A B H).val = H.val := rfl

/-- The inverse all-algebra correspondence retains the same complete natural linear family. -/
@[simp] theorem naturalChangeHomEquiv_symm_val (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n)
    (H : (⟨m, A⟩ : NaturalModels R S) ⟶ (interpretationPullbackFunctor i).obj ⟨n, B⟩) :
    ((naturalChangeHomEquiv i A B).symm H).val = H.val := rfl

/-- The natural all-H equivalence reads the existing fixed-interpretation native Hom equivalence at every algebra. -/
theorem naturalChangeHomEquiv_native (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) (H : NaturalLinearPrimitiveChange i A B)
    (K : Type u) [CommRing K] [Algebra R K] :
    (naturalChangeHomEquiv i A B H).realModelHom K ≫ eqToHom (B.interpretationPullback_evaluate i K) =
      PrimitiveModelMap.modelHomEquiv i (A.evaluate K) (B.evaluate K) ⟨H.val.app K, H.property K⟩ := by
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, Model.eqToHom_apply, NaturalLinearPrimitiveChange.realModelHom_apply,
    PrimitiveModelMap.modelHomEquiv_apply]
  rfl

/-- The existing fixed-interpretation comparison equivalence keeps the same all-algebra native change. -/
theorem naturalChangeHomEquiv_commaCore (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) (H : NaturalLinearPrimitiveChange i A B)
    (K : Type u) [CommRing K] [Algebra R K] :
    (((primitiveComparisonEquivalence i).functor.obj
      (⟨A.evaluate K, B.evaluate K, ⟨H.val.app K, H.property K⟩⟩ : PrimitiveChange i)).of).hom =
      (naturalChangeHomEquiv i A B H).realModelHom K ≫ eqToHom (B.interpretationPullback_evaluate i K) :=
  (naturalChangeHomEquiv_native i A B H K).symm

end NaturalChangeHoms
end SHIGURE.PolynomialRealizations
