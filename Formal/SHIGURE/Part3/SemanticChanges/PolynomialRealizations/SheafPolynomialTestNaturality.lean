import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialStructureCore
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality

/-! # Actual test morphisms and the original typed term evaluator

The independent primitive naturality and the finite input point equivalence
construct a genuine Part I structure map for every morphism of test schemes.
The existing structure-map evaluation theorem then transports every original
typed term, including local binding. No coefficient presentation or degree
bound is required for this naturality.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

namespace SheafPolynomialStructure

variable (A : SheafPolynomialStructure X sig) {T T' : Scheme.{u}}

/-- The original total primitive commutes with every actual test-scheme pullback. -/
theorem total_test_naturality (g : T ⟶ X) (h : T' ⟶ T) (f : sig.Total)
    (xs : Assignment (fun s => ModulePoint (A.carrier s) g) (sig.totalArity f).inputs) :
    modulePointPullback g h (A.carrier (sig.totalArity f).output)
        ((A.toStructure T g).total f xs) =
      (A.toStructure T' (h ≫ g)).total f
        (xs.map (fun s => modulePointPullback g h (A.carrier s))) := by
  change modulePointPullback g h (A.carrier (sig.totalArity f).output)
      ((A.total f).app T g ((polynomialInputPointEquiv A.carrier _ g).symm xs)) =
    (A.total f).app T' (h ≫ g)
      ((polynomialInputPointEquiv A.carrier _ (h ≫ g)).symm
        (xs.map (fun s => modulePointPullback g h (A.carrier s))))
  rw [(A.total f).naturality]
  exact congrArg ((A.total f).app T' (h ≫ g))
    (polynomialInputPointEquiv_symm_pullback A.carrier _ g h xs)

/-- The original marked quantity commutes with every actual test-scheme pullback. -/
theorem quantity_test_naturality (g : T ⟶ X) (h : T' ⟶ T) (q : sig.Quantity)
    (xs : Assignment (fun s => ModulePoint (A.carrier s) g) (sig.quantityArity q).inputs) :
    modulePointPullback g h (A.carrier (sig.quantityArity q).output)
        ((A.toStructure T g).quantity q xs) =
      (A.toStructure T' (h ≫ g)).quantity q
        (xs.map (fun s => modulePointPullback g h (A.carrier s))) := by
  change modulePointPullback g h (A.carrier (sig.quantityArity q).output)
      ((A.quantity q).app T g ((polynomialInputPointEquiv A.carrier _ g).symm xs)) =
    (A.quantity q).app T' (h ≫ g)
      ((polynomialInputPointEquiv A.carrier _ (h ≫ g)).symm
        (xs.map (fun s => modulePointPullback g h (A.carrier s))))
  rw [(A.quantity q).naturality]
  exact congrArg ((A.quantity q).app T' (h ≫ g))
    (polynomialInputPointEquiv_symm_pullback A.carrier _ g h xs)

/-- Every morphism of original test schemes induces an actual Part I structure map. -/
def testStructureMap (g : T ⟶ X) (h : T' ⟶ T) :
    StructureMap (A.toStructure T g) (A.toStructure T' (h ≫ g)) where
  onSort s := modulePointPullback g h (A.carrier s)
  total_comm := A.total_test_naturality g h
  quantity_comm := A.quantity_test_naturality g h
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- The actual structure map retains the original module-point pullback at every sort. -/
@[simp] theorem testStructureMap_onSort (g : T ⟶ X) (h : T' ⟶ T)
    (s : sig.SortType) (x : ModulePoint (A.carrier s) g) :
    (A.testStructureMap g h).onSort s x = modulePointPullback g h (A.carrier s) x := rfl

/-- The actual test structure map preserves the original evaluation relation of every typed term. -/
theorem term_evaluates_test_naturality (g : T ⟶ X) (h : T' ⟶ T)
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (xs : Assignment (fun s => ModulePoint (A.carrier s) g) Γ)
    (y : ModulePoint (A.carrier s) g)
    (hy : t.Evaluates (A.toStructure T g) xs y) :
    t.Evaluates (A.toStructure T' (h ≫ g))
      (xs.map (fun s => modulePointPullback g h (A.carrier s)))
      (modulePointPullback g h (A.carrier s) y) :=
  (A.testStructureMap g h).evaluates_map t xs y hy

/-- Every typed total value commutes with the actual test pullback, including terms with local binding. -/
theorem term_totalValue_test_naturality (g : T ⟶ X) (h : T' ⟶ T)
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (xs : Assignment (fun s => ModulePoint (A.carrier s) g) Γ) :
    modulePointPullback g h (A.carrier s) (t.totalValue (A.toStructure T g) xs) =
      t.totalValue (A.toStructure T' (h ≫ g))
        (xs.map (fun s => modulePointPullback g h (A.carrier s))) := by
  apply Term.evaluates_unique (A.toStructure T' (h ≫ g)) t
    (xs.map (fun s => modulePointPullback g h (A.carrier s)))
  · exact A.term_evaluates_test_naturality g h t xs _
      (Term.evaluates_totalValue (A.toStructure T g) t xs)
  · exact Term.evaluates_totalValue (A.toStructure T' (h ≫ g)) t _

/-- A specified test triangle retains the actual equality comparison in every original term value. -/
theorem term_totalValue_test_naturality_over {g : T ⟶ X} {g' : T' ⟶ X}
    (a : Over.mk g' ⟶ Over.mk g) {Γ : List sig.SortType} {s : sig.SortType}
    (t : Term sig Γ s) (xs : Assignment (fun s => ModulePoint (A.carrier s) g) Γ) :
    modulePointPullbackOver a (A.carrier s) (t.totalValue (A.toStructure T g) xs) =
      t.totalValue (A.toStructure T' g')
        (xs.map (fun s => modulePointPullbackOver a (A.carrier s))) := by
  obtain ⟨h, hh, rfl⟩ := Over.homMk_surjective a
  change T' ⟶ T at h
  change h ≫ g = g' at hh
  subst g'
  simpa only [modulePointPullbackOver, Scheme.Modules.pullbackCongr,
    eqToIso_refl, Iso.refl_hom, NatTrans.id_app, CategoryTheory.Category.comp_id] using
    A.term_totalValue_test_naturality g h t xs

end SheafPolynomialStructure

end SHIGURE.PolynomialRealizations
