import Formal.SHIGURE.Part2.StackQuantities.QuantityLaws
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateScalarLaws

/-! # One typed declaration for both diagram quantities and their native scalar syntax

Every application retains the declared vector input occurrences. In the native
linear syntax the same tuple is tensor-linearized, including the unit for an
empty tuple. The diagram compilation keeps the original primitive and its
individual arguments. It introduces no tensor carrier or auxiliary primitive.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities SHIGURE.SemanticChanges
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Lift the finite carrier labels to the universe of the Part II module sorts. -/
abbrev Sorts (D : DiagramSignature) := ULift.{u} (Fin D.carrierCount)
/-- The declared quantity signature has an empty type of set-valued sorts. -/
abbrev Sets := PEmpty.{u+1}

/-- Interpret a carrier label as the corresponding module input type. -/
def moduleSort (D : DiagramSignature) (s : Fin D.carrierCount) : LinearInputType (Sorts.{u} D) Sets :=
  .module ⟨s⟩

/-- Ordered tensor generators of the actual input occurrences of a native primitive. -/
def domain (D : DiagramSignature) : {n : ℕ} → (Fin n → Fin D.carrierCount) →
    LinearInputType (Sorts.{u} D) Sets
  | 0, _ => .scalar
  | n + 1, a => .tensor (moduleSort D (a 0)) (domain D (fun i : Fin n => a i.succ))

/-- The linear primitive signature shares its symbol indices with the original diagram. -/
def signature (D : DiagramSignature) (kind : Fin D.primitiveCount → Bool) : PrimitiveLinearSignature (Sorts.{u} D) Sets where
  Symbol := ULift.{u} {f : Fin D.primitiveCount // kind f = false}
  source p := domain D (D.input p.down.val)
  target p := moduleSort D (D.output p.down.val)

/-- The module-valued diagram signature uses no auxiliary set operation symbols. -/
def setSignature : PrimitiveSetSignature Sets.{u} where
  Symbol := PEmpty.{u+1}
  arity := PEmpty.elim
  input p := PEmpty.elim p
  output := PEmpty.elim

/-- The quantity component is explicitly marked in the same diagram signature and has fixed value sort. -/
abbrev Component (D : DiagramSignature) (kind : Fin D.primitiveCount → Bool) :=
  {p : (Σ f : Fin D.primitiveCount, Fin (D.rank (D.output f))) //
    kind p.1 = true ∧ D.fixedSort (D.output p.1)}

/-- Native scalar quantities live on the actual tensor of their declared inputs. -/
def quantities (D : DiagramSignature) (k : Type u) (kind : Fin D.primitiveCount → Bool) :
    QuantitySignature k (Sorts.{u} D) Sets (signature D kind) where
  Quantity := ULift.{u} (Component D kind)
  type p := { generators := domain D (D.input p.down.val.1)
              relations := .sum PEmpty.{u+1} PEmpty.elim
              differential := .zero _ _ }

/-- One native variable, of its own original module sort, per original context slot. -/
def inputs {n : ℕ} (Γ : Fin n → Fin D.carrierCount) : LawInputs (Sorts.{u} D) Sets where
  moduleArity := n
  moduleType i := moduleSort D (Γ i)
  setArity := 0
  setType := Fin.elim0

variable {n : ℕ} {Γ : Fin n → Fin D.carrierCount} {kind : Fin D.primitiveCount → Bool}

/-- Form the tensor of the original argument terms, in declaration order. -/
def tuple {k : Type u} [One k] : {d : ℕ} → (a : Fin d → Fin D.carrierCount) →
    (∀ i, ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) (moduleSort D (a i))) →
    ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) (domain D a)
  | 0, _, _ => .scalar 1
  | d + 1, a, y => .tensor (y 0) (tuple (fun i : Fin d => a i.succ) (fun i => y i.succ))

/-- Vector terms keep declaration names before either interpretation is chosen. -/
inductive Word (D : DiagramSignature) (k : Type u) (kind : Fin D.primitiveCount → Bool) {n : ℕ} (Γ : Fin n → Fin D.carrierCount) :
    Fin D.carrierCount → Type u
  | var (i : Fin n) : Word D k kind Γ (Γ i)
  | app (f : {p : Fin D.primitiveCount // kind p = false}) (args : ∀ i, Word D k kind Γ (D.input f.val i)) :
      Word D k kind Γ (D.output f.val)
  | zero (s) : Word D k kind Γ s
  | plus {s} (x y : Word D k kind Γ s) : Word D k kind Γ s
  | scale {s} (a : k) (x : Word D k kind Γ s) : Word D k kind Γ s

/-- Direct compilation to the original typed diagram operations. -/
def Word.typed : ∀ {s}, Word D k kind Γ s → D.typedShape.Term k
    (fun i => D.originalSort (Γ i)) (D.originalSort s)
  | _, .var i => .variable i
  | _, .app f args => @PolynomialChangeShape.Term.primitive D.typedShape k n _ f.val (fun i => (args i).typed)
  | _, .zero _ => .zero _
  | _, .plus x y => .add x.typed y.typed
  | _, .scale a x => .smul a x.typed

/-- The original native module term, with its actual primitive linearized on the tensor argument. -/
def Word.native : ∀ {s}, Word D k kind Γ s →
    ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) (moduleSort D s)
  | _, .var i => ModuleInputTerm.variable (k := k) (σ := signature D kind) (τ := setSignature) (V := inputs Γ) i
  | _, .app f args =>
    let symbol : (signature D kind).Symbol := ULift.up f
    .linear (LinearExpression.primitive (k := k) (σ := signature D kind) symbol)
      (tuple (D.input f.val) (fun i => (args i).native))
  | _, .zero _ => .linear (.zero .scalar _) (.scalar 1)
  | _, .plus x y => .add x.native y.native
  | _, .scale a x => .linear (.scale a (.identity _)) x.native

/-- Scalar terms apply the marked original quantity to its typed arguments, and use all ring operations. -/
inductive Source (D : DiagramSignature) (k : Type u) (kind : Fin D.primitiveCount → Bool)
    {n : ℕ} (Γ : Fin n → Fin D.carrierCount) where
  | scalar (a : k)
  | quantity (p : Component D kind) (args : ∀ i, Word D k kind Γ (D.input p.val.1 i))
  | add (a b : Source D k kind Γ)
  | mul (a b : Source D k kind Γ)
  | neg (a : Source D k kind Γ)


/-- Projection to the real Chapter 6 scalar AST, using exactly its quantity, addition, product and negation. -/
def Source.native : Source D k kind Γ →
    ScalarLawTerm setSignature (inputs Γ) (quantities D k kind)
  | .scalar a => .scalar a
  | .quantity p args => .quantity ⟨p⟩ (tuple (D.input p.val.1) (fun i => (args i).native))
  | .add a b => .add a.native b.native
  | .mul a b => .mul a.native b.native
  | .neg a => .neg a.native

/-- Projection to the scalar Law language already consumed by the canonical diagram assembly. -/
def Source.formula : Source D k kind Γ → ScalarFormula D k (fun i => D.originalSort (Γ i))
  | .scalar a => .scalar a
  | .quantity p args => .variable (ScalarProbe.primitive p.val.1 p.property.2 (fun i => (args i).typed) p.val.2)
  | .add a b => .add a.formula b.formula
  | .mul a b => .mul a.formula b.formula
  | .neg a => .mul (.scalar (-1)) a.formula

/-- A complete pair in the given signature, with one immutable source for both projections. -/
structure Law (D : DiagramSignature) (k : Type u) (kind : Fin D.primitiveCount → Bool) where
  count : ℕ
  ctx : Fin count → Fin D.carrierCount
  lhs : Source D k kind ctx
  rhs : Source D k kind ctx

/-- This is the very value that can occupy `Declarations.scalarLaw`. -/
def Law.compile (l : Law D k kind) : ScalarLaw D k :=
  ⟨l.count, fun i => D.originalSort (l.ctx i), l.lhs.formula, l.rhs.formula⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
