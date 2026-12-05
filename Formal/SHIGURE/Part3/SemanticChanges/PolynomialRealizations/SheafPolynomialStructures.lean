import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialStructureCore
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates
import Formal.SHIGURE.Part1.Models
import Formal.SHIGURE.Part2.Schemes.ConstantRank

/-! # Independent locally free polynomial models

Operations are independent natural functions on every actual test scheme.
Their degree predicate uses generic affine coordinates; no chosen coefficient
or descent inverse occurs in the data. Laws are the original Part I Laws.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X : Scheme.{u}} {sig : Signature.{u}}

/-- Boundedness is imposed on the independent natural operations, rather than coefficient witnesses. -/
def SheafPolynomialStructure.HasDegreeBounds (A : SheafPolynomialStructure X sig)
    (d : SheafPolynomialDegreeBounds sig) : Prop :=
  (∀ f, HasSheafDegreeLE _ _ (d.total f) (A.total f)) ∧
    ∀ q, HasSheafDegreeLE _ _ (d.quantity q) (A.quantity q)

/-- A model has the specified actual carrier ranks, degree bounds and original Laws on every test. -/
structure SheafPolynomialModel (X : Scheme.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) where
  /-- The independent primitive natural functions and their real sheaf carriers. -/
  str : SheafPolynomialStructure X T.signature
  /-- The stipulated finite locally free rank at each sort. -/
  carrierRank : ∀ s, IsFiniteLocallyFreeOfRank (str.carrier s) (rank s)
  /-- The separately verified total-degree bounds. -/
  bounded : str.HasDegreeBounds d
  /-- Each original Law holds on each test scheme, with the original term evaluator. -/
  holds : ∀ (Y : Scheme.{u}) (g : Y ⟶ X), T.Holds (str.toStructure Y g)

/-- The Law and boundedness witnesses are propositions, so the actual structure determines a model. -/
@[ext] theorem SheafPolynomialModel.ext {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {A B : SheafPolynomialModel X T rank d} (structures : A.str = B.str) : A = B := by
  cases A
  cases B
  cases structures
  rfl

/-- Evaluation retains the actual theory and Law witnesses, not a separate polynomial wrapper. -/
def SheafPolynomialModel.toModel {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (Y : Scheme.{u}) (g : Y ⟶ X) : Model T :=
  ⟨A.str.toStructure Y g, A.holds Y g⟩

end SHIGURE.PolynomialRealizations
