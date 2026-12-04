import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMultilinearRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAdmissibility

/-! # The native sublanguage determined by the declaration type of each original primitive -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable {kind : Fin D.primitiveCount → Bool}

/-- Original declaration type. A native quantity has its declared fixed value
sort, and an ordinary native map has its tensor-linearized input type. -/
inductive Role (D : DiagramSignature) (kind : Fin D.primitiveCount → Bool) (f : Fin D.primitiveCount)
  | polynomial
  | native (quantity_fixed : kind f = true → D.fixedSort (D.output f))

/-- Return whether a role declares its primitive in the native subsignature. -/
def Role.nativeFlag {f} : Role D kind f → Bool
  | .polynomial => false
  | .native _ => true

/-- Assign each original primitive a role specifying whether it belongs to the native subsignature. -/
abbrev Profile (D : DiagramSignature) (kind : Fin D.primitiveCount → Bool) :=
  (f : Fin D.primitiveCount) → Role D kind f

namespace Profile
variable (P : Profile D kind)

/-- The original primitive labels selected by the native profile. -/
abbrev Named := {f : Fin D.primitiveCount // (P f).nativeFlag = true}

/-- Recover the original primitive label of a numbered native primitive. -/
def original (f : Fin (Nat.card P.Named)) : Fin D.primitiveCount :=
  ((Finite.equivFin P.Named).symm f).val

/-- Distinct numbered native primitives have distinct original labels. -/
theorem original_injective : Function.Injective P.original :=
  Subtype.val_injective.comp (Finite.equivFin P.Named).symm.injective

/-- Every marked declaration occurs in the native signature. -/
theorem occurs (f : Fin D.primitiveCount) (h : (P f).nativeFlag = true) : ∃ i, P.original i = f := by
  refine ⟨Finite.equivFin P.Named ⟨f,h⟩, ?_⟩
  simp only [original,Equiv.symm_apply_apply]

/-- The native signature has the same carrier indices and ranks. Its operation
indices are the complete subtype of the original native declarations. -/
def signature : DiagramSignature :=
  { D with
    primitiveCount := Nat.card P.Named
    arity := fun f => D.arity (P.original f)
    input := fun f => D.input (P.original f)
    output := fun f => D.output (P.original f)
    degree := fun f => D.degree (P.original f)
    fixedPrimitive := fun f => D.fixedPrimitive (P.original f)
    fixedPrimitive_input := fun f => D.fixedPrimitive_input (P.original f)
    fixedPrimitive_output := fun f => D.fixedPrimitive_output (P.original f) }

/-- A native primitive inherits its ordinary or marked quantity kind from its original label. -/
abbrev quantityKind (f : Fin P.signature.primitiveCount) := kind (P.original f)

/-- A marked native quantity has a fixed output sort, as required by its native role. -/
theorem quantity_fixed (f : Fin P.signature.primitiveCount) :
    P.quantityKind f = true → P.signature.fixedSort (P.signature.output f) := by
  let a := (Finite.equivFin P.Named).symm f
  have h := a.property
  change kind a.val = true → D.fixedSort (D.output a.val)
  cases e : P a.val with
  | polynomial => simp [e,Role.nativeFlag] at h
  | native fixed => exact fixed

/-- Keep the carriers, edges, frames and parameters, retaining exactly the primitive operations
selected by the native profile. -/
def restrict (A : SemanticData D R) : SemanticData P.signature R where
  primitive f j := A.primitive (P.original f) j
  edge := A.edge
  frame := A.frame
  frameInverse := A.frameInverse
  parameter := A.parameter

/-- Restrict a semantic comparison to the selected primitives by retaining its carrier maps and
their corresponding preservation equations. -/
def restrictComparison {A B : SemanticData D R} (g : SemanticComparison A B) :
    SemanticComparison (P.restrict A) (P.restrict B) where
  onCarrier := g.onCarrier
  natural := g.natural
  primitive f := g.primitive (P.original f)
  edge := g.edge
  frame := g.frame
  fixedSort := g.fixedSort
  parameter := g.parameter

/-- Restrict a raw semantic object to the native subsignature, retaining degree bounds for selected
primitives and the frame inverse equations. -/
def restrictRaw (c : k →+* R) (A : SemanticObject (rawPresentation D k) c) :
    SemanticObject (rawPresentation P.signature k) c :=
  ⟨P.restrict A.val, fun f => A.property.1 (P.original f), fun _ _ _ i => i.elim0,
    A.property.2.2.1,fun i => i.elim0,fun i => i.elim0⟩

/-- Include every coordinate term by its actual original names. -/
def includeTerm {n : ℕ} : P.signature.CoordinateTerm k n → D.CoordinateTerm k n
  | .variable i => .variable i
  | .scalar a => .scalar a
  | .parameter a => .parameter a
  | .add t u => .add (includeTerm t) (includeTerm u)
  | .mul t u => .mul (includeTerm t) (includeTerm u)
  | .primitive f xs j => .primitive (P.original f) (fun i => includeTerm (xs i)) j
  | .edge e xs j => .edge e (fun i => includeTerm (xs i)) j
  | .frame a xs j => .frame a (fun i => includeTerm (xs i)) j
  | .frameInverse a xs j => .frameInverse a (fun i => includeTerm (xs i)) j

/-- The included term on the original data and the native term on the restricted data have the same
value on each test algebra. -/
theorem includeTerm_eval (c : k →+* R) (A : SemanticData D R) {T : Type u} [CommRing T] [Algebra R T]
    {n : ℕ} (x : Fin n → T) (t : P.signature.CoordinateTerm k n) :
    A.eval c x (P.includeTerm t) = (P.restrict A).eval c x t := by
  induction t with
  | «variable» | scalar | parameter => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb
  | primitive f ys j ih => exact congrArg (A.primitive (P.original f) j).run (funext ih)
  | edge e ys j ih => exact congrFun (congrArg (A.edge e).run (funext ih)) j
  | frame a ys j ih => exact congrFun (congrArg (A.frame a).run (funext ih)) j
  | frameInverse a ys j ih => exact congrFun (congrArg (A.frameInverse a).run (funext ih)) j

/-- Embed both sides of a native coordinate equation into the original diagram signature while
retaining its arity. -/
def includeEquation (e : PolynomialDiagramSchema.ScalarEquation P.signature k) : PolynomialDiagramSchema.ScalarEquation D k :=
  ⟨e.arity,P.includeTerm e.lhs,P.includeTerm e.rhs⟩

/-- A native equation holds on the restricted data exactly when its included equation holds on the
original data. -/
theorem includeEquation_iff (e : PolynomialDiagramSchema.ScalarEquation P.signature k) (c : k →+* R) (A : SemanticData D R) :
    (P.includeEquation e).Holds c A ↔ e.Holds c (P.restrict A) := by
  unfold PolynomialDiagramSchema.ScalarEquation.Holds
  simp only [includeEquation, P.includeTerm_eval]

end Profile
end SHIGURE.ConstrainedChanges.PolynomialCandidates.NativeTyping
