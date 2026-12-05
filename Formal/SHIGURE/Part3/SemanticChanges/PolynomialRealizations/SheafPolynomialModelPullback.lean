import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputFiniteness
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBoundedPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientMapPullback

/-! # Arbitrary pullback of independent polynomial models and all linear arrows

The actual module pullback supplies each carrier. Primitive operations use
the independent natural-map pullback, precomposed by the inverse finite
coproduct comparison. On every original test scheme, the module composition
comparison gives a genuine Part I structure isomorphism with the original
composite test. This isomorphism transports every original Law.

Implementation notes: finite coproduct projections prove the typed input
comparison before any model or operation is instantiated. No flatness,
invertibility of a state map, or effectivity certificate is an input.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent

variable {X Y : Scheme.{u}}

/-- The inverse finite coproduct comparison retains each actual pulled-back input projection. -/
private theorem inputBaseProjection {S : Type u} (f : Y ⟶ X)
    (E : S → X.Modules) (Γ : List S) (v : Σ s, Var Γ s) :
    (PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun p : (Σ s, Var Γ s) => E p.1)).inv ≫
      (Scheme.Modules.pullback f).map
        (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) v) =
      inputCoproductProjection
        (fun p : (Σ s, Var Γ s) => (Scheme.Modules.pullback f).obj (E p.1)) v := by
  rw [← inputCoproductProjection_pullback]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The true finite input comparison transports every original typed position, including repetitions. -/
theorem polynomialInputPointEquiv_baseChange {S : Type u} (f : Y ⟶ X)
    (E : S → X.Modules) (Γ : List S) {Z : Scheme.{u}} (g : Z ⟶ Y)
    (xs : Assignment (fun s => ModulePoint ((Scheme.Modules.pullback f).obj (E s)) g) Γ) :
    ((polynomialInputPointEquiv (fun s => (Scheme.Modules.pullback f).obj (E s)) Γ g).symm xs) ≫
        (Scheme.Modules.pullback g).map
          (PreservesCoproduct.iso (Scheme.Modules.pullback f)
            (fun p : (Σ s, Var Γ s) => E p.1)).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app (polynomialInputModule E Γ) =
      (polynomialInputPointEquiv E Γ (g ≫ f)).symm
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (E s))) := by
  apply (polynomialInputPointEquiv E Γ (g ≫ f)).injective
  rw [Equiv.apply_symm_apply]
  apply Assignment.ext
  intro s v
  rw [polynomialInputPointEquiv_apply]
  have hn := (Scheme.Modules.pullbackComp g f).hom.naturality
    (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩)
  change (Scheme.Modules.pullback g).map
      ((Scheme.Modules.pullback f).map
        (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩)) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (E s) =
    (Scheme.Modules.pullbackComp g f).hom.app (polynomialInputModule E Γ) ≫
      (Scheme.Modules.pullback (g ≫ f)).map
        (inputCoproductProjection (fun p : (Σ s, Var Γ s) => E p.1) ⟨s, v⟩) at hn
  simp only [Category.assoc, Assignment.map_apply]
  rw [← hn, ← (Scheme.Modules.pullback g).map_comp_assoc, inputBaseProjection]
  have hp := congrArg (fun a : Assignment
      (fun s => ModulePoint ((Scheme.Modules.pullback f).obj (E s)) g) Γ => a.get v)
    ((polynomialInputPointEquiv (fun s => (Scheme.Modules.pullback f).obj (E s)) Γ g).apply_symm_apply xs)
  change (polynomialInputPointEquiv (fun s => (Scheme.Modules.pullback f).obj (E s)) Γ g
      ((polynomialInputPointEquiv (fun s => (Scheme.Modules.pullback f).obj (E s)) Γ g).symm xs)).get v =
    xs.get v at hp
  rw [polynomialInputPointEquiv_apply] at hp
  simpa only [Category.assoc] using congrArg
    (fun z : unitModule Z ⟶ (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj (E s)) =>
      z ≫ (Scheme.Modules.pullbackComp g f).hom.app (E s)) hp

namespace SheafPolynomialStructure

variable {sig : Signature.{u}}

/-- Pull back the independent carriers and operations using the actual finite input comparison. -/
def pullback (f : Y ⟶ X) (A : SheafPolynomialStructure X sig) : SheafPolynomialStructure Y sig where
  carrier s := (Scheme.Modules.pullback f).obj (A.carrier s)
  total op := (SheafNaturalMap.ofModuleHom
    (PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun p : (Σ s, Var (sig.totalArity op).inputs s) => A.carrier p.1)).inv).comp
        ((A.total op).pullback f)
  quantity q := (SheafNaturalMap.ofModuleHom
    (PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun p : (Σ s, Var (sig.quantityArity q).inputs s) => A.carrier p.1)).inv).comp
        ((A.quantity q).pullback f)

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The pulled total primitive evaluates to the original primitive at the composite test. -/
theorem pullback_total (f : Y ⟶ X) (A : SheafPolynomialStructure X sig)
    (Z : Scheme.{u}) (g : Z ⟶ Y) (op : sig.Total)
    (xs : Assignment ((A.pullback f).toStructure Z g).carrier (sig.totalArity op).inputs) :
    ((A.pullback f).toStructure Z g).total op xs ≫
        (Scheme.Modules.pullbackComp g f).hom.app (A.carrier (sig.totalArity op).output) =
      (A.toStructure Z (g ≫ f)).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.carrier s))) := by
  change ((A.total op).app Z (g ≫ f)
      (((polynomialInputPointEquiv (fun s => (Scheme.Modules.pullback f).obj (A.carrier s)) _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (PreservesCoproduct.iso (Scheme.Modules.pullback f)
          (fun p : (Σ s, Var (sig.totalArity op).inputs s) => A.carrier p.1)).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app _) ≫
      (Scheme.Modules.pullbackComp g f).inv.app _) ≫
      (Scheme.Modules.pullbackComp g f).hom.app _ = _
  simp only [Category.assoc, Iso.inv_hom_id_app, CategoryTheory.Category.comp_id]
  rw [polynomialInputPointEquiv_baseChange]
  rfl

/-- The pulled marked quantity uses the same original output sort and composite-test comparison. -/
theorem pullback_quantity (f : Y ⟶ X) (A : SheafPolynomialStructure X sig)
    (Z : Scheme.{u}) (g : Z ⟶ Y) (q : sig.Quantity)
    (xs : Assignment ((A.pullback f).toStructure Z g).carrier (sig.quantityArity q).inputs) :
    ((A.pullback f).toStructure Z g).quantity q xs ≫
        (Scheme.Modules.pullbackComp g f).hom.app (A.carrier (sig.quantityArity q).output) =
      (A.toStructure Z (g ≫ f)).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.carrier s))) := by
  change ((A.quantity q).app Z (g ≫ f)
      (((polynomialInputPointEquiv (fun s => (Scheme.Modules.pullback f).obj (A.carrier s)) _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (PreservesCoproduct.iso (Scheme.Modules.pullback f)
          (fun p : (Σ s, Var (sig.quantityArity q).inputs s) => A.carrier p.1)).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app _) ≫
      (Scheme.Modules.pullbackComp g f).inv.app _) ≫
      (Scheme.Modules.pullbackComp g f).hom.app _ = _
  simp only [Category.assoc, Iso.inv_hom_id_app, CategoryTheory.Category.comp_id]
  rw [polynomialInputPointEquiv_baseChange]
  rfl

/-- The native composition comparison gives an actual Part I structure map on every test. -/
def pullbackTestStructureMap (f : Y ⟶ X) (A : SheafPolynomialStructure X sig)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    StructureMap ((A.pullback f).toStructure Z g) (A.toStructure Z (g ≫ f)) where
  onSort s x := x ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.carrier s)
  total_comm := A.pullback_total f Z g
  quantity_comm := A.pullback_quantity f Z g
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- Postcomposition with the original module composition iso is a point equivalence. -/
private def pullbackTestPointEquiv (f : Y ⟶ X) (E : X.Modules)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    ModulePoint ((Scheme.Modules.pullback f).obj E) g ≃ ModulePoint E (g ≫ f) where
  toFun x := x ≫ (Scheme.Modules.pullbackComp g f).hom.app E
  invFun x := x ≫ (Scheme.Modules.pullbackComp g f).inv.app E
  left_inv x := by
    simp only [Category.assoc, Iso.hom_inv_id_app]
    exact CategoryTheory.Category.comp_id x
  right_inv x := by simp only [Category.assoc, Iso.inv_hom_id_app, CategoryTheory.Category.comp_id]

/-- All original test structures are isomorphic through their actual module composition comparisons. -/
def pullbackTestStructureIso (f : Y ⟶ X) (A : SheafPolynomialStructure X sig)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    (A.pullback f).toStructure Z g ≅ A.toStructure Z (g ≫ f) :=
  (A.pullbackTestStructureMap f Z g).iso_of_bijective_reflects
    (fun s => (pullbackTestPointEquiv f (A.carrier s) Z g).bijective)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

/-- The native test isomorphism reads the complete original composition comparison at every sort. -/
@[simp] theorem pullbackTestStructureIso_hom (f : Y ⟶ X) (A : SheafPolynomialStructure X sig)
    (Z : Scheme.{u}) (g : Z ⟶ Y) (s : sig.SortType)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj (A.carrier s)) g) :
    (A.pullbackTestStructureIso f Z g).hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.carrier s) := rfl

end SheafPolynomialStructure

/-- The established coefficient theorems retain a primitive's degree after its actual input comparison. -/
private theorem pulledOperation_degree {S : Type u} (f : Y ⟶ X)
    (E : S → X.Modules) (Γ : List S) (F : X.Modules)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E s)) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap (polynomialInputModule E Γ) F)
    (hη : HasSheafDegreeLE _ _ d η) :
    HasSheafDegreeLE _ _ d
      ((SheafNaturalMap.ofModuleHom (PreservesCoproduct.iso (Scheme.Modules.pullback f)
        (fun p : (Σ s, Var Γ s) => E p.1)).inv).comp (η.pullback f)) := by
  let hInput := polynomialInputModule_finiteLocallyFree E Γ hE
  exact HasSheafDegreeLE.precomp _ hInput.pullback
    (polynomialInputModule_finiteLocallyFree _ Γ (fun s => (hE s).pullback)) hF.pullback d
    (hη.pullback f hInput hF d)

/-- Actual arbitrary pullback retains every declared total and quantity bound. -/
theorem SheafPolynomialStructure.HasDegreeBounds.pullback {sig : Signature.{u}}
    (f : Y ⟶ X) {A : SheafPolynomialStructure X sig}
    (hE : ∀ s, IsFiniteLocallyFreeModule (A.carrier s))
    (d : SheafPolynomialDegreeBounds sig) (hA : A.HasDegreeBounds d) :
    (A.pullback f).HasDegreeBounds d := by
  constructor
  · intro op
    exact pulledOperation_degree f A.carrier _ _ hE (hE _) (d.total op) (A.total op) (hA.1 op)
  · intro q
    exact pulledOperation_degree f A.carrier _ _ hE (hE _) (d.quantity q) (A.quantity q) (hA.2 q)

namespace SheafPolynomialModel

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}

/-- Pull back a model with its original rank, degree and every original Law. -/
def pullback (f : Y ⟶ X) (A : SheafPolynomialModel X T n d) : SheafPolynomialModel Y T n d where
  str := A.str.pullback f
  carrierRank s := (A.carrierRank s).pullback
  bounded := SheafPolynomialStructure.HasDegreeBounds.pullback f
    (fun s => (A.carrierRank s).1) d A.bounded
  holds Z g l := Structure.law_holds_of_iso (A.str.pullbackTestStructureIso f Z g).symm
    (A.holds Z (g ≫ f) l)

/-- The model's underlying independent structure is the actual pulled structure. -/
@[simp] theorem pullback_str (f : Y ⟶ X) (A : SheafPolynomialModel X T n d) :
    (A.pullback f).str = A.str.pullback f := rfl

/-- Every actual pulled model evaluates isomorphically to the original composite-test model. -/
def pullbackTestModelIso (f : Y ⟶ X) (A : SheafPolynomialModel X T n d)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    (A.pullback f).toModel Z g ≅ A.toModel Z (g ≫ f) :=
  ObjectProperty.isoMk _ (A.str.pullbackTestStructureIso f Z g)

end SheafPolynomialModel

/-- Composition comparisons commute with every actual sheaf map, with no invertibility hypothesis. -/
private theorem pulledCarrierMap_test (f : Y ⟶ X) {E F : X.Modules} (a : E ⟶ F)
    {Z : Scheme.{u}} (g : Z ⟶ Y) (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    (x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a)) ≫
        (Scheme.Modules.pullbackComp g f).hom.app F =
      (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
        (Scheme.Modules.pullback (g ≫ f)).map a := by
  simpa only [Category.assoc] using congrArg (fun k => x ≫ k)
    ((Scheme.Modules.pullbackComp g f).hom.naturality a)

/-- The same native map square commutes at each original typed input position. -/
private theorem pulledCarrierMap_assignment {S : Type u} (f : Y ⟶ X)
    {E F : S → X.Modules} (a : ∀ s, E s ⟶ F s) {Γ : List S}
    {Z : Scheme.{u}} (g : Z ⟶ Y)
    (xs : Assignment (fun s => ModulePoint ((Scheme.Modules.pullback f).obj (E s)) g) Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (a s)))).map
        (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (F s)) =
      (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (E s))).map
        (fun s x => x ≫ (Scheme.Modules.pullback (g ≫ f)).map (a s)) := by
  apply Assignment.ext
  intro s v
  exact pulledCarrierMap_test f (a s) g (xs v)

namespace SheafPolynomialHom

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {aRank bRank : T.signature.SortType → ℕ}
  {aBounds bBounds : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X T aRank aBounds} {B : SheafPolynomialModel X T bRank bBounds}

/-- Pull back every linear model arrow, including rectangular and noninvertible state maps. -/
def pullback (f : Y ⟶ X) (H : SheafPolynomialHom A B) :
    SheafPolynomialHom (A.pullback f) (B.pullback f) where
  onSort s := (Scheme.Modules.pullback f).map (H.onSort s)
  total_comm Z g op xs := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _))).mp
    change (((A.str.pullback f).toStructure Z g).total op xs ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (H.onSort _))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _) =
      ((B.str.pullback f).toStructure Z g).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback f).map (H.onSort s)))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _)
    rw [pulledCarrierMap_test, A.str.pullback_total, H.total_comm, B.str.pullback_total]
    exact congrArg ((B.str.toStructure Z (g ≫ f)).total op)
      (pulledCarrierMap_assignment f H.onSort g xs).symm
  quantity_comm Z g q xs := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _))).mp
    change (((A.str.pullback f).toStructure Z g).quantity q xs ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (H.onSort _))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _) =
      ((B.str.pullback f).toStructure Z g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback f).map (H.onSort s)))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _)
    rw [pulledCarrierMap_test, A.str.pullback_quantity, H.quantity_comm, B.str.pullback_quantity]
    exact congrArg ((B.str.toStructure Z (g ≫ f)).quantity q)
      (pulledCarrierMap_assignment f H.onSort g xs).symm

/-- The pulled model arrow retains each original native module pullback map. -/
@[simp] theorem pullback_onSort (f : Y ⟶ X) (H : SheafPolynomialHom A B) (s) :
    (H.pullback f).onSort s = (Scheme.Modules.pullback f).map (H.onSort s) := rfl

end SheafPolynomialHom

/-- Arbitrary scheme pullback is an actual functor on every fixed-rank, fixed-bound model category. -/
def sheafPolynomialModelPullback {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (f : Y ⟶ X) : SheafPolynomialModel X T n d ⥤ SheafPolynomialModel Y T n d where
  obj A := A.pullback f
  map H := H.pullback f
  map_id A := by
    apply SheafPolynomialHom.ext
    funext s
    exact (Scheme.Modules.pullback f).map_id (A.str.carrier s)
  map_comp H K := by
    apply SheafPolynomialHom.ext
    funext s
    exact (Scheme.Modules.pullback f).map_comp (H.onSort s) (K.onSort s)

end SHIGURE.PolynomialRealizations
