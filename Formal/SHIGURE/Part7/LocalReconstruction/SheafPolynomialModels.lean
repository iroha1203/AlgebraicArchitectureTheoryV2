import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialGraphs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LocallyFreePolynomialModels

/-! # Primitive tables and locally free models over a scheme

## Implementation notes

In Theorem 22.2a(3) the input of a primitive can have repeated sorts and
can be empty. Use the actual input module and its equivalence of test points
with assignments. The local objects have all their own graph tables, rank
conditions, and Laws evaluated on each test scheme. Number and degree of the
primitives are unrestricted. The tests on relations and partial operators
are those of the original total-signature category of Part 3.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory PolynomialRealizations SchemeDescent

noncomputable section

/-- Separate local tables for every named operation and every marked quantity. -/
@[ext] structure Primitives (X : Scheme.{u}) (σ : Signature.{u}) where
  /-- The actual carrier modules of the local graphs. -/
  carrier : σ.SortType → X.Modules
  /-- Each total operation has its own graph on its typed input. -/
  total (f : σ.Total) : Graph (polynomialInputModule carrier (σ.totalArity f).inputs)
    (carrier (σ.totalArity f).output)
  /-- Each quantity retains its specified output sort. -/
  quantity (q : σ.Quantity) : Graph (polynomialInputModule carrier (σ.quantityArity q).inputs)
    (carrier (σ.quantityArity q).output)

namespace Primitives

variable {X : Scheme.{u}} {σ : Signature.{u}}

/-- Read the given operation at every test and record all its finite parts. -/
def read (A : SheafPolynomialStructure X σ) : Primitives X σ where
  carrier := A.carrier
  total f := Graph.read (A.total f)
  quantity q := Graph.read (A.quantity q)

/-- Each natural operation is assembled independently on the actual modules. -/
def assemble (G : Primitives X σ) : SheafPolynomialStructure X σ where
  carrier := G.carrier
  total f := (G.total f).natural
  quantity q := (G.quantity q).natural

/-- Simp cancels assembly after reading and leaves the operations on the given modules. -/
@[simp] theorem assemble_read (A : SheafPolynomialStructure X σ) : (read A).assemble = A :=
  SheafPolynomialStructure.ext rfl
    (heq_of_eq (funext fun f => Graph.natural_read (A.total f)))
    (heq_of_eq (funext fun q => Graph.natural_read (A.quantity q)))

/-- Simp cancels reading after assembly and leaves the primitive graph tables. -/
@[simp] theorem read_assemble (G : Primitives X σ) : read G.assemble = G :=
  Primitives.ext rfl
    (heq_of_eq (funext fun f => Graph.read_natural (G.total f)))
    (heq_of_eq (funext fun q => Graph.read_natural (G.quantity q)))

variable [IsEmpty σ.Rel] [IsEmpty σ.Partial]

/-- Direct interpretation of the tables at one arbitrary scheme over the base. -/
def evaluate (G : Primitives X σ) (Y : Scheme.{u}) (g : Y ⟶ X) : Structure σ where
  carrier s := ModulePoint (G.carrier s) g
  total f xs := (G.total f).app Y g ((polynomialInputPointEquiv G.carrier _ g).symm xs)
  quantity q xs := (G.quantity q).app Y g ((polynomialInputPointEquiv G.carrier _ g).symm xs)
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- Assembled operations give the direct local interpretation on each test. -/
theorem assemble_evaluate (G : Primitives X σ) (Y : Scheme.{u}) (g : Y ⟶ X) :
    G.assemble.toStructure Y g = G.evaluate Y g := rfl

/-- Direct interpretation of the observed graphs gives the original test structure. -/
theorem evaluate_read (A : SheafPolynomialStructure X σ) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (read A).evaluate Y g = A.toStructure Y g := by
  rw [← assemble_evaluate, assemble_read]

/-- Typed terms on a test agree even with repeated variables and intermediate bindings. -/
theorem term_evaluation (G : Primitives X σ) {Γ : List σ.SortType} {s : σ.SortType}
    (t : Term σ Γ s) (Y : Scheme.{u}) (g : Y ⟶ X)
    (xs : Assignment (fun v => ModulePoint (G.carrier v) g) Γ) :
    t.totalValue (G.assemble.toStructure Y g) xs = t.totalValue (G.evaluate Y g) xs := rfl

end Primitives

/-- Local object with independently supplied rank, graphs and testwise verification of Laws. -/
@[ext] structure ModelTable (X : Scheme.{u}) (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] where
  /-- The rank is attached to each original sort name. -/
  rank : T.signature.SortType → ℕ
  /-- The input data are the independent graphs before imposing the Laws. -/
  data : Primitives X T.signature
  /-- The carrier modules realize the required ranks. -/
  carrierRank (s) : IsFiniteLocallyFreeOfRank (data.carrier s) (rank s)
  /-- Check all original Laws on the singleton readings. -/
  laws (Y : Scheme.{u}) (g : Y ⟶ X) : T.Holds (data.evaluate Y g)

namespace ModelTable

variable {X : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Evaluate a local object directly as a native Part 1 model over a test. -/
def evaluate (G : ModelTable X T) (Y : Scheme.{u}) (g : Y ⟶ X) : Model T :=
  ⟨G.data.evaluate Y g, G.laws Y g⟩

/-- All independent local operations together give a Part 3 model. -/
def assemble (G : ModelTable X T) : LocallyFreePolynomialModels X T :=
  ⟨G.rank, G.data.assemble, G.carrierRank, G.laws⟩

/-- A Part 3 model supplies compatible graphs with their testwise Laws. -/
def read (A : LocallyFreePolynomialModels X T) : ModelTable X T where
  rank := A.1
  data := Primitives.read A.str
  carrierRank := A.2.property.1
  laws Y g := by
    rw [Primitives.evaluate_read]
    exact A.2.property.2 Y g

/-- Theorem 22.2a(3). Simp removes the round trip and retains the Part 3 model with its ranks. -/
@[simp] theorem assemble_read (A : LocallyFreePolynomialModels X T) : (read A).assemble = A :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Primitives.assemble_read A.str)))

/-- Theorem 22.2a(3). Simp removes the round trip and retains all local declaration tables. -/
@[simp] theorem read_assemble (G : ModelTable X T) : read G.assemble = G :=
  ModelTable.ext rfl (Primitives.read_assemble G.data)

/-- Assembly agrees with direct model evaluation on every test scheme. -/
theorem assemble_evaluate (G : ModelTable X T) (Y : Scheme.{u}) (g : Y ⟶ X) :
    G.assemble.toModel Y g = G.evaluate Y g := rfl

end ModelTable

end

end SHIGURE.Reconstruction.SheafPolynomial
