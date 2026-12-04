import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityEvaluation

/-! # Normalize actual Chapter 6 module arguments in a declared vector context

A pure tensor is a tuple of operands, not a concatenated coordinate column.
Intermediate sums can have any index set: every actual summand carries its own
tag. No translation of a variable, a linear expression, or a quantity argument
is accepted from the caller.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
open SHIGURE.StackQuantities

variable {D : DiagramSignature} {k : Type u} [CommRing k]
variable {kind : Fin D.primitiveCount → Bool} {n : ℕ} {Γ : Fin n → Fin D.carrierCount}

/-- A pure monomial in the native input module syntax. -/
def Pure (D : DiagramSignature) (k : Type u) (kind : Fin D.primitiveCount → Bool) {n : ℕ}
    (Γ : Fin n → Fin D.carrierCount) : LinearInputType (Sorts.{u} D) Sets → Type u
  | .scalar => PUnit
  | .module s => Word D k kind Γ s.down
  | .freeSet j => PEmpty.elim j
  | .sum I ps => Σ i : I, Pure D k kind Γ (ps i)
  | .tensor p q => Pure D k kind Γ p × Pure D k kind Γ q

/-- Finite linear sums over the written base ring. -/
abbrev Expansion (p : LinearInputType (Sorts.{u} D) Sets) :=
  List (k × Pure D k kind Γ p)

namespace Expansion
variable {p q : LinearInputType (Sorts.{u} D) Sets}

/-- Form the expansion with one pure term of coefficient one. -/
def singleton (a : Pure D k kind Γ p) : Expansion (k := k) (kind := kind) (Γ := Γ) p := [(1, a)]

/-- Multiply every coefficient of an expansion by the given scalar, leaving its pure terms intact. -/
def scale (r : k) (x : Expansion (k := k) (kind := kind) (Γ := Γ) p) :
    Expansion (k := k) (kind := kind) (Γ := Γ) p :=
  x.map fun a => (r * a.1, a.2)

/-- Substitute an expansion for each pure term, scaling its coefficients by the coefficient of that
term before concatenation. -/
def linear (x : Expansion (k := k) (kind := kind) (Γ := Γ) p)
    (f : Pure D k kind Γ p → Expansion (k := k) (kind := kind) (Γ := Γ) q) :
    Expansion (k := k) (kind := kind) (Γ := Γ) q :=
  x.flatMap fun a => scale a.1 (f a.2)

/-- Form the tensor expansion by pairing pure terms and multiplying their coefficients. -/
def tensor (x : Expansion (k := k) (kind := kind) (Γ := Γ) p)
    (y : Expansion (k := k) (kind := kind) (Γ := Γ) q) :
    Expansion (k := k) (kind := kind) (Γ := Γ) (.tensor p q) :=
  x.flatMap fun a => y.map fun b => (a.1 * b.1, (a.2, b.2))

end Expansion

/-- Recover each argument of a pure tensor in exactly the original declaration order. -/
def operands : {d : ℕ} → (a : Fin d → Fin D.carrierCount) →
    Pure D k kind Γ (domain D a) → ∀ i, Word D k kind Γ (a i)
  | 0, _, _, i => i.elim0
  | d + 1, a, z, i =>
      Fin.cons (α := fun j => Word D k kind Γ (a j)) z.1
        (operands (fun j : Fin d => a j.succ) z.2) i

/-- Apply the genuine linear expression to a pure input. Each primitive node
invokes its own named operation. Sums, tensor products and symmetries use the
corresponding algebraic operations on the finite normal expansion. -/
def applyLinear : ∀ {p q}, LinearExpression (k := k) (Sorts D) Sets (signature D kind) p q →
    Pure D k kind Γ p → Expansion (k := k) (kind := kind) (Γ := Γ) q := by
  intro p q expression
  induction expression with
  | primitive o => exact fun x => Expansion.singleton (.app o.down (operands (D.input o.down.val) x))
  | identity _ => exact Expansion.singleton
  | zero _ _ => exact fun _ => []
  | compose _ _ hf hg => exact fun x => Expansion.linear (hf x) hg
  | add _ _ hf hg => exact fun x => hf x ++ hg x
  | scale a _ hf => exact fun x => Expansion.scale a (hf x)
  | tensor _ _ hf hg => exact fun x => Expansion.tensor (hf x.1) (hg x.2)
  | «include» I p i => exact fun x => Expansion.singleton (p := .sum I p) ⟨i, x⟩
  | sumMap _ _ _ _ hf => exact fun x => hf x.1 x.2
  | swap _ _ => exact fun x => Expansion.singleton (x.2, x.1)
  | associate _ _ _ => exact fun x => Expansion.singleton (x.1.1, (x.1.2, x.2))
  | associateInv _ _ _ => exact fun x => Expansion.singleton ((x.1, x.2.1), x.2.2)

/-- Normalize the actual original module input syntax, without assigning custom interpretations to its constructors. -/
def expandInput : ∀ {p}, ModuleInputTerm (k := k) (σ := signature D kind) setSignature (inputs Γ) p →
    Expansion (k := k) (kind := kind) (Γ := Γ) p
  | _, .variable i => Expansion.singleton (.var i)
  | _, .scalar a => [(a, PUnit.unit)]
  | .freeSet j, .setGenerator _ => PEmpty.elim j
  | _, .linear f t => Expansion.linear (expandInput t) (applyLinear f)
  | _, .tensor t w => Expansion.tensor (expandInput t) (expandInput w)
  | _, .add t w => expandInput t ++ expandInput w

/-- Each pure tensor is fed into the same quantity at its original, possibly nonunary, arity. -/
def quantityExpansion (q : Component D kind)
    (xs : Expansion (k := k) (kind := kind) (Γ := Γ) (domain D (D.input q.val.1))) :
    Source D k kind Γ :=
  xs.foldr (fun a t => .add (.mul (.scalar a.1) (.quantity q (operands (D.input q.val.1) a.2))) t)
    (.scalar 0)

/-- Lower any original Part II scalar AST over the diagram's own declarations. -/
def normalize : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind) → Source D k kind Γ
  | .scalar a => .scalar a
  | .quantity i t => quantityExpansion i.down (expandInput t)
  | .add a b => .add (normalize a) (normalize b)
  | .mul a b => .mul (normalize a) (normalize b)
  | .neg a => .neg (normalize a)

/-- Both original sides, in exactly the common signature and all original vector-variable slots. -/
structure NativeLaw (D : DiagramSignature) (k : Type u) (kind : Fin D.primitiveCount → Bool) where
  count : ℕ
  ctx : Fin count → Fin D.carrierCount
  lhs : ScalarLawTerm setSignature (inputs ctx) (quantities D k kind)
  rhs : ScalarLawTerm setSignature (inputs ctx) (quantities D k kind)

/-- A single raw source law determines the typed assembly row, including its original ring operations. -/
def NativeLaw.declared (l : NativeLaw D k kind) : Law D k kind :=
  ⟨l.count, l.ctx, normalize l.lhs, normalize l.rhs⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
