import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmetic
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRestricted

/-! # Polynomial Laws on the declaration supports of Setting 10.1

## Implementation notes

Use the two original equation languages of Proposition 7.9 on a common
declaration support. A test only on sections of the base might miss
differences seen after base change, so keep all test schemes for both
the typed equations and those with scalar arithmetic.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext DeclarationContext.Selected DeclFields PolyDecl PolyBridge

universe u v
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
  {k : Type u} [CommRing k]

/-- A family of typed and scalar polynomial equations with its references. -/
structure Written (k : Type u) (P : PrimitivePresentation.{u}) where
  /-- All references retained simultaneously, including the input sorts. -/
  refs : Set (Declaration P)
  /-- Indices for the ordinary equations. -/
  plain : Type u
  /-- Equations on the primitive symbols of the selected signature. -/
  equations : plain → ActualPolynomialEquation (signature (closure refs))
  /-- Indices for equations using scalar arithmetic. -/
  arithmetic : Type u
  /-- Polynomial operations, sums and scalar actions over the same support. -/
  scalar : arithmetic → ArithmeticEquation k (signature (closure refs))

/-- Restrict a coefficient model by retaining its fields on the smaller context. -/
def reduct (h : V ≤ U) (A : Whole r b S U) : Whole r b S V :=
  realize ((res (rules S P r b) h).obj (decompose A))

/-- Restricting and reading a field leaves the original declaration untouched. -/
theorem decompose_reduct (h : V ≤ U) (A : Whole r b S U) :
    decompose (reduct h A) = (res (rules S P r b) h).obj (decompose A) :=
  decompose_realize _

/-- Lift a change of declaration representatives through the full comparison. -/
def liftIso {A B : LocalData r b S U} (e : A ≅ B) : realize A ≅ realize B :=
  letI := fields_isEquivalence r b S U
  (fields r b S U).preimageIso (eqToIso (decompose_realize A) ≪≫ e ≪≫
    (eqToIso (decompose_realize B)).symm)

variable (c : k →+* Γ(S, ⊤)) (L : Written k P)

/-- The actual term evaluator and the original scalar Law semantics of Chapter 7. -/
def Holds (A : Whole r b S (closure L.refs)) : Prop :=
  (∀ (T : Scheme.{u}) (g : T ⟶ S) (i : L.plain),
    (L.equations i).toLaw.Holds (A.str.toStructure T g)) ∧
  ∀ j, A.str.SatisfiesLaw c (L.scalar j).2.2

/-- Transport each equation by the induced isomorphism on every test. -/
theorem holds_of_iso {A B : Whole r b S (closure L.refs)} (e : A ≅ B) :
    Holds c L A → Holds c L B := by
  rintro ⟨h, d⟩
  constructor
  · intro T g i
    exact Structure.law_holds_of_iso ((PolyBridge.theory (closure L.refs)).modelProperty.ι.mapIso
      ((sheafPolynomialEvaluation T g).mapIso e)) (h T g i)
  · intro j
    exact (SheafPolynomialModel.satisfiesLaw_iff_iso e c (L.scalar j).2.2).mp (d j)

variable (r b)

/-- Apply the supported equation test to declarations. -/
def condition : Condition (rules S P r b) where
  refs := L.refs
  test A := Holds c L (realize A)
  invariant e := holds_of_iso c L (liftIso e)

/-- On the whole support, the test recovers precisely the original equations. -/
theorem test_whole (A : Whole r b S (closure L.refs)) :
    (condition r b c L).test (decompose A) ↔ Holds c L A := by
  change Holds c L (realize (decompose A)) ↔ _
  rw [realize_decompose]

end SHIGURE.PolySupport
