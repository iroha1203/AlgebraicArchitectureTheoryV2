import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeQuantityRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantityNormalization

/-! # Finite tensor elaboration retaining the written scalar quantity applications

## Implementation notes

Every raw linear constructor is evaluated by the existing symbolic expansion
of the input tensor. A small sum eliminator acts on the tag of a particular
summand, so the resulting list is finite without a finite index assumption.
An empty native argument expansion still becomes a term applying the
original scalar quantity. An operation with one or more slots gets its
zero vectors. A nullary operation retains its scalar input as a multiplier.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity

open SHIGURE.StackQuantities

variable {D : DiagramSignature} {k R T : Type u} [CommRing k]
variable {kind : Fin D.primitiveCount → Bool} {n : ℕ} {Γ : Fin n → Fin D.carrierCount}

/-- The written zero input to a native scalar quantity, with its name intact.
The tensor unit has a scalar generator in the nullary case. -/
def quantityAtZero (q : Component D kind) : Source D k kind Γ :=
  if h : D.arity q.val.1 = 0 then
    .mul (.scalar 0) (.quantity q (fun i => (Fin.cast h i).elim0))
  else
    .quantity q (fun i => .zero (D.input q.val.1 i))

/-- Finite elaboration of a written argument of a named native quantity.
In the case of a zero argument, the elaboration still uses the quantity. -/
def writtenQuantity (q : Component D kind)
    (xs : Expansion (k := k) (kind := kind) (Γ := Γ) (domain D (D.input q.val.1))) :
    Source D k kind Γ :=
  match xs with
  | [] => quantityAtZero q
  | _ :: _ => quantityExpansion q xs

/-- Elaborate all Chapter 6 scalar constructors with the original
quantity names and the finite formal operands obtained from their arguments. -/
def writtenScalar : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind) → Source D k kind Γ
  | .scalar a => .scalar a
  | .quantity q t => writtenQuantity q.down (expandInput t)
  | .add a b => .add (writtenScalar a) (writtenScalar b)
  | .mul a b => .mul (writtenScalar a) (writtenScalar b)
  | .neg a => .neg (writtenScalar a)

/-- Preserve the original variable context and both source expressions for
the named theory. The separate residual compiler uses their normal forms. -/
def NativeLaw.written (l : NativeLaw D k kind) : Law D k kind :=
  ⟨l.count, l.ctx, writtenScalar l.lhs, writtenScalar l.rhs⟩

variable [CommRing R] [CommRing T] [Algebra R T]
variable (c : k →+* R) (A : SemanticData D R)
variable (x : ∀ i, Fin (D.rank (Γ i)) → T)

private theorem quantityAtZero_run (q : Component D kind)
    (typed : NativeTyping.Multilinear A q.val.1) :
    (quantityAtZero (Γ := Γ) q).run c A x = 0 := by
  unfold quantityAtZero
  split
  · simp only [Source.run, map_zero, zero_mul]
  · rename_i h
    obtain ⟨F, hF⟩ := typed T
    change NativeTyping.operation A q.val.1 0 q.val.2 = 0
    rw [← hF, F.map_coord_zero ⟨0, Nat.pos_of_ne_zero h⟩ rfl]
    rfl

private theorem writtenQuantity_run (q : Component D kind)
    (xs : Expansion (k := k) (kind := kind) (Γ := Γ) (domain D (D.input q.val.1)))
    (typed : NativeTyping.Multilinear A q.val.1) :
    (writtenQuantity q xs).run c A x = (quantityExpansion q xs).run c A x := by
  cases xs with
  | nil =>
    change (quantityAtZero q).run c A x = algebraMap R T (c 0)
    rw [map_zero, map_zero]
    exact quantityAtZero_run c A x q typed
  | cons _ _ => rfl

/-- On the same native candidate, the actual written expression and the
residual expansion have equal values on every test algebra. -/
theorem writtenScalar_run (t : ScalarLawTerm setSignature (inputs Γ) (quantities D k kind))
    (typed : ∀ f, NativeTyping.Multilinear A f) :
    (writtenScalar t).run c A x = (normalize t).run c A x := by
  induction t with
  | scalar _ => rfl
  | quantity q t => exact writtenQuantity_run c A x q.down (expandInput t) (typed q.down.val.1)
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha

omit [CommRing T] [Algebra R T] in
/-- Modelhood of the written expression comes from the existing native
typing and raw Law rows of the same candidate. -/
theorem NativeLaw.written_holds_iff (l : NativeLaw D k kind)
    (typed : ∀ f, NativeTyping.Multilinear A f) :
    l.written.Holds c A ↔ l.declared.Holds c A := by
  constructor <;> intro h T _ _ y
  · exact (writtenScalar_run c A y l.lhs typed).symm.trans
      ((h T y).trans (writtenScalar_run c A y l.rhs typed))
  · exact (writtenScalar_run c A y l.lhs typed).trans
      ((h T y).trans (writtenScalar_run c A y l.rhs typed).symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.DeclaredQuantity
