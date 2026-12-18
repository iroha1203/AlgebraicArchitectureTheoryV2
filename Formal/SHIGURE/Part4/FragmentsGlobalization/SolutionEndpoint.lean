import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRecords
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryModel

/-! # Endpoint models from one section in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries
variable {I : Type w} [Category.{z} I] {F : Iᵒᵖ ⥤ Type t}
  {T : Theory.{u}} {X Y : T.signature.SortType → Type u}

/-- Recorded answers with their domains, coverage and stagewise Law tests.
The solution object may determine different operations for each choice. -/
structure Endpoint (F : Iᵒᵖ ⥤ Type t) (T : Theory.{u}) (X : T.signature.SortType → Type u) where
  /-- The inputs recorded at each stage. -/
  keys : I → Set (Input (sig := T.signature) X)
  /-- Actual answers on each local solution. -/
  answers : Records F Answer keys
  /-- Each possible input is recorded somewhere. -/
  covers : ∀ k, ∃ i, k ∈ keys i
  /-- For every section, each observed antecedent has a later witness. -/
  tests : ∀ x : F.sections, ∀ l (e : Assignment X (T.law l).context) i,
    verified (supplied (answers.sheet x i)) (T.law l).input e →
    ∃ j, Nonempty (i ⟶ j) ∧ verified (supplied (answers.sheet x j)) (T.law l).conclusion e

variable [IsFiltered I] (A : Endpoint F T X) (x : F.sections)

/-- Use reachability only for the tests on a section of the original
diagram. All parallel arrows have already acted on its solutions. -/
def Endpoint.build : Model T := by
  letI : Preorder I :=
    { le := fun i j => Nonempty (i ⟶ j)
      le_refl := fun i => ⟨𝟙 i⟩
      le_trans := fun _ _ _ p q => ⟨p.some ≫ q.some⟩ }
  haveI : Nonempty I := IsFiltered.nonempty
  have upper (i j : I) : ∃ l, i ≤ l ∧ j ≤ l :=
    ⟨IsFiltered.max i j,⟨IsFiltered.leftToMax i j⟩,⟨IsFiltered.rightToMax i j⟩⟩
  exact modelOfTests T A.covers (A.answers.sheet x) upper
    (fun _ _ h => A.answers.inc (Classical.choice h))
    (fun i j h => A.answers.stable x i j (Classical.choice h)) (A.tests x)

/-- The endpoint uses the precise carriers and answers from this section. -/
theorem Endpoint.realizes (i : I) (k) (p : k ∈ A.keys i) :
    read (A.build x).obj k = A.answers.sheet x i k p :=
  realize_at A.covers (A.answers.sheet x) (A.answers.agree x) i k p

end SHIGURE.Solutions
