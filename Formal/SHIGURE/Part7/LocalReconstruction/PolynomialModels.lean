import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialGraphs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModelCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermNaturalMaps

/-! # Free polynomial models assembled from primitive tables

## Implementation notes

The local objects for Theorem 22.2a(3) have a rank family, a graph for each
declared total operation and quantity, and the original Laws checked at each
test algebra. A signature may have infinitely many declarations. Each graph
has all finite parts, and no polynomial, model or choice of an antecedent
appears in the local data. This file uses the total signature of the actual
Part 3 category. The separate equation-carrier construction handles domains
cut out by ideals.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial

open PolynomialRealizations MvPolynomial

noncomputable section

/-- All free primitive graphs before imposing any Laws, with the original typed
argument positions and each output coordinate of Part 3. -/
@[ext] structure Primitives (R : Type u) [CommRing R] (σ : Signature.{u})
    (rank : σ.SortType → ℕ) where
  /-- One natural graph for each primitive operation, including nullary operations. -/
  total (f : σ.Total) : Graph R (InputCoordinate rank (σ.totalArity f).inputs)
    (ULift.{u} (Fin (rank (σ.totalArity f).output)))
  /-- Quantity graphs use their own input profile and declared output sort. -/
  quantity (q : σ.Quantity) : Graph R (InputCoordinate rank (σ.quantityArity q).inputs)
    (ULift.{u} (Fin (rank (σ.quantityArity q).output)))

namespace Primitives

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {rank : σ.SortType → ℕ}

/-- Read each primitive separately, retaining the original sort ranks.
Simp projects the operation and quantity slots to their individual graph readings. -/
@[simps total quantity] def read (A : NaturalStructure R σ rank) : Primitives R σ rank where
  total f := Graph.read (A.total f)
  quantity q := Graph.read (A.quantity q)

/-- Assemble the independently specified primitive tables into actual natural maps. -/
def assemble (G : Primitives R σ rank) : NaturalStructure R σ rank where
  total f := (G.total f).natural
  quantity q := (G.quantity q).natural

/-- Simp cancels assembly after reading and leaves the primitive natural maps. -/
@[simp] theorem assemble_read (A : NaturalStructure R σ rank) : (read A).assemble = A :=
  NaturalStructure.ext (funext fun f => Graph.natural_read (A.total f))
    (funext fun q => Graph.natural_read (A.quantity q))

/-- Simp cancels reading after assembly and leaves all the primitive tables. -/
@[simp] theorem read_assemble (G : Primitives R σ rank) : read G.assemble = G :=
  Primitives.ext (funext fun f => Graph.read_natural (G.total f))
    (funext fun q => Graph.read_natural (G.quantity q))

/-- Each assembled total operation has the singleton graph polynomial at every coordinate. -/
theorem coefficients_total (G : Primitives R σ rank) (f : σ.Total)
    (i : Fin (rank (σ.totalArity f).output)) :
    G.assemble.coefficients.total f i = (G.total f).polynomial ⟨i⟩ := rfl

/-- Quantity coefficients are recovered from their own generic input. -/
theorem coefficients_quantity (G : Primitives R σ rank) (q : σ.Quantity)
    (i : Fin (rank (σ.quantityArity q).output)) :
    G.assemble.coefficients.quantity q i = (G.quantity q).polynomial ⟨i⟩ := rfl

variable [IsEmpty σ.Rel] [IsEmpty σ.Partial]

/-- The Part 1 interpretation at one test uses only the immediate graph readings.
The two emptiness conditions are those of the Part 3 total-signature category. -/
def evaluate (G : Primitives R σ rank) (S : Type u) [CommRing S] [Algebra R S] : Structure σ where
  carrier s := Fin (rank s) → S
  total f xs j := (G.total f).app S (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p
  quantity q xs j := (G.quantity q).app S (assignmentCoordinatesEquiv rank S _ xs) ⟨j⟩

/-- Evaluation of the assembled family is the direct interpretation of the local tables. -/
theorem assemble_evaluate (G : Primitives R σ rank) (S : Type u) [CommRing S] [Algebra R S] :
    G.assemble.toStructure S = G.evaluate S := rfl

/-- Every primitive reading of a natural family returns its actual Part 1 structure. -/
theorem evaluate_read (A : NaturalStructure R σ rank) (S : Type u) [CommRing S] [Algebra R S] :
    (read A).evaluate S = A.toStructure S := by
  rw [← assemble_evaluate, assemble_read]

/-- Theorem 22.2a(3). All typed term evaluations, including repeated variables
and let bindings, agree with the coefficients extracted by the Part 3 evaluator. -/
theorem term_evaluation (G : Primitives R σ rank) {Γ : List σ.SortType} {s : σ.SortType}
    (t : Term σ Γ s) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun v => Fin (rank v) → S) Γ) (j : Fin (rank s)) :
    aeval (assignmentCoordinatesEquiv rank S Γ xs) (G.assemble.termPolynomial t j) =
      t.totalValue (G.evaluate S) xs j :=
  G.assemble.termPolynomial_aeval t S xs j

end Primitives

/-- Theorem 22.2a(3). The object tests are the actual Laws on the singleton
readings, with the same total signatures as `NaturalModels` in Part 3. -/
@[ext] structure ModelTable (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] where
  /-- Keep the original rank of every named sort. -/
  rank : T.signature.SortType → ℕ
  /-- All the independent primitive tables, before testing the required Laws. -/
  data : Primitives R T.signature rank
  /-- Evaluate the original Laws on the recovered values at every algebra. -/
  laws (A : CommAlgCat.{u} R) : T.Holds (data.evaluate A)

namespace ModelTable

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Interpret the local primitive tables at one actual test algebra. -/
def evaluate (X : ModelTable R T) (S : Type u) [CommRing S] [Algebra R S] : Model T :=
  ⟨X.data.evaluate S, X.laws (CommAlgCat.of R S)⟩

/-- Construct a Part 3 model from the primitive readings and direct Law checks. -/
def assemble (X : ModelTable R T) : NaturalModels R T :=
  ⟨X.rank, X.data.assemble, fun S _ _ => X.laws (CommAlgCat.of R S)⟩

/-- Every Part 3 model supplies a compatible family on all finite supports. -/
def read (A : NaturalModels R T) : ModelTable R T where
  rank := A.1
  data := Primitives.read A.2.val
  laws S := by
    rw [Primitives.evaluate_read]
    exact A.2.property S

/-- Theorem 22.2a(3). Simp removes the round trip and retains the Part 3 model with its ranks. -/
@[simp] theorem assemble_read (A : NaturalModels R T) : (read A).assemble = A :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Primitives.assemble_read A.2.val)))

/-- Theorem 22.2a(3). Simp removes the round trip and retains the local tables with their ranks. -/
@[simp] theorem read_assemble (X : ModelTable R T) : read X.assemble = X :=
  ModelTable.ext rfl (heq_of_eq (Primitives.read_assemble X.data))

/-- At every coefficient algebra assembly agrees with the direct evaluation in Part 1. -/
theorem assemble_evaluate (X : ModelTable R T) (S : Type u) [CommRing S] [Algebra R S] :
    X.assemble.2.evaluate S = X.evaluate S := rfl

end ModelTable

end

end SHIGURE.Reconstruction.Polynomial
