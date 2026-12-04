import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSignature
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantitySupport

/-! # The original native scalar Law in the named theory

The typed operands use the ordinary original native primitive names, and
each scalar application uses the component name from the native profile.
The scalar syntax never projects a coordinate of an arbitrary vector.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE DeclaredQuantity

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable (C : V.ChartDeclarations) (N : V.NativeSource k) (v : Fin V.vertexCount)
variable {n : ℕ} {Γ : Fin n → Fin V.carrierCount}
variable (ctxAt : ∀ i, (V.sortOwner (Γ i)).At v)

private abbrev LocalContext : List (V.PartISort v) :=
  finContext (fun i => V.vectorSort v (⟨Γ i, ctxAt i⟩ : V.SortAt v))

private abbrev NamedTerm (r : V.PartISort v) :=
  SHIGURE.Term (namedSignature C N v) (LocalContext v ctxAt) r

private def applyBuiltin (b : V.PartIBuiltin v k)
    (keep : C.includesOperation (Operation.total (.inl b)))
    (x : Assignment (NamedTerm C N v ctxAt) (V.partIBuiltinArity v b).inputs) :
    NamedTerm C N v ctxAt (V.partIBuiltinArity v b).output :=
  SHIGURE.Term.app (sig := namedSignature C N v) (Γ := LocalContext v ctxAt)
    (Operation.total (Subtype.mk (Sum.inl b) keep)) (fun i => x i)

private def scalarTerm (a : k) : NamedTerm C N v ctxAt none :=
  applyBuiltin C N v ctxAt (.scalarConstant a) trivial .empty

private def lowerWord : ∀ {s}
    (t : Word N.profile.signature k N.profile.quantityKind Γ s) (present : (V.sortOwner s).At v),
    ScalarLawCompiler.typedSupports (V := V) N.profile.original v t.typed →
    NamedTerm C N v ctxAt (V.vectorSort v ⟨s,present⟩)
  | _, .var i, _, _ => .var (finVar (fun j => V.vectorSort v ⟨Γ j, ctxAt j⟩) i)
  | _, .app f args, _, h =>
    let p : V.PrimitiveAt v := ⟨N.profile.original f.val, h.1⟩
    let x := finAssignment (V.partIPrimitiveInput v p)
      (fun i => lowerWord (args i) (V.inputAt v p.val p.property i) (h.2 i))
    SHIGURE.Term.app (sig := namedSignature C N v) (Γ := LocalContext v ctxAt)
      (Operation.total (Subtype.mk (Sum.inr (Subtype.mk p f.property)) trivial)) (fun j => x j)
  | _, .zero s, present, _ =>
    applyBuiltin C N v ctxAt (.vectorZero ⟨s,present⟩) trivial .empty
  | s, .plus a b, present, h =>
    applyBuiltin C N v ctxAt (.vectorAdd ⟨s,present⟩) trivial
      (.cons (lowerWord a present h.1) (.cons (lowerWord b present h.2) .empty))
  | s, .scale a t, present, h =>
    applyBuiltin C N v ctxAt (.vectorSmul ⟨s,present⟩) trivial
      (.cons (scalarTerm C N v ctxAt a) (.cons (lowerWord t present h) .empty))

private def lowerScalar : ∀ (t : Source N.profile.signature k N.profile.quantityKind Γ),
    ScalarLawCompiler.formulaSupports (V := V) N.profile.original v t.formula →
    NamedTerm C N v ctxAt none
  | .scalar a, _ => scalarTerm C N v ctxAt a
  | .quantity p args, h =>
    let q : V.NativeComponentAt N v := ⟨p,h.2.1⟩
    let x := finAssignment (V.partIPrimitiveInput v q.primitive)
      (fun i => lowerWord C N v ctxAt (args i) (V.inputAt v _ q.primitive.property i) (h.2.2 i))
    SHIGURE.Term.app (sig := namedSignature C N v) (Γ := LocalContext v ctxAt)
      (Operation.quantity (Sum.inr q)) (fun j => x j)
  | .add a b, h =>
    applyBuiltin C N v ctxAt .scalarAdd trivial
      (.cons (lowerScalar a h.1) (.cons (lowerScalar b h.2) .empty))
  | .mul a b, h =>
    applyBuiltin C N v ctxAt .scalarMul trivial
      (.cons (lowerScalar a h.1) (.cons (lowerScalar b h.2) .empty))
  | .neg a, h =>
    applyBuiltin C N v ctxAt .scalarMul trivial
      (.cons (scalarTerm C N v ctxAt (-1)) (.cons (lowerScalar a h.2) .empty))

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
variable (c : k →+* R) (A : SemanticData V.signature R)
variable (x : Assignment (V.partICarrier v T) (LocalContext v ctxAt))

private abbrev writtenInputs (i : Fin n) : Fin (V.rank (Γ i)) → T :=
  x (finVar (fun j => V.vectorSort v ⟨Γ j, ctxAt j⟩) i)

private theorem lowerWord_value : ∀ {s}
    (t : Word N.profile.signature k N.profile.quantityKind Γ s) (present : (V.sortOwner s).At v)
    (h : ScalarLawCompiler.typedSupports (V := V) N.profile.original v t.typed),
    (lowerWord C N v ctxAt t present h).totalValue (namedStructure C N c A) x =
    t.run c (N.profile.restrict A) (writtenInputs v ctxAt x)
  | _, .var _, _, _ => rfl
  | _, .app f args, _, h => by
    let p : V.PrimitiveAt v := ⟨N.profile.original f.val, h.1⟩
    funext j
    change (A.primitive p.val j).run
        (fun a => ((finAssignment (V.partIPrimitiveInput v p)
          (fun i => lowerWord C N v ctxAt (args i) (V.inputAt v _ p.property i) (h.2 i)))
          (finVar (V.partIPrimitiveInput v p) a.1)).totalValue (namedStructure C N c A) x a.2) =
      (A.primitive p.val j).run (fun a => (args a.1).run c (N.profile.restrict A) (writtenInputs v ctxAt x) a.2)
    simp only [finAssignment_finVar]
    exact congrArg (A.primitive p.val j).run (funext fun a =>
      congrFun (lowerWord_value (args a.1) (V.inputAt v _ p.property a.1) (h.2 a.1)) a.2)
  | _, .zero _, _, _ => rfl
  | s, .plus a b, present, h =>
    congrArg₂ (fun a b : Fin (V.rank s) → T => a + b)
      (lowerWord_value a present h.1) (lowerWord_value b present h.2)
  | s, .scale a t, present, h =>
    congrArg (fun z : Fin (V.rank s) → T => algebraMap R T (c a) • z)
      (lowerWord_value t present h)

private theorem lowerScalar_value : ∀ (t : Source N.profile.signature k N.profile.quantityKind Γ)
    (h : ScalarLawCompiler.formulaSupports (V := V) N.profile.original v t.formula),
    (lowerScalar C N v ctxAt t h).totalValue (namedStructure C N c A) x =
    t.run c (N.profile.restrict A) (writtenInputs v ctxAt x)
  | .scalar a, _ => rfl
  | .quantity p args, h => by
    let q : V.NativeComponentAt N v := ⟨p,h.2.1⟩
    change (A.primitive q.primitive.val q.index).run
        (fun a => ((finAssignment (V.partIPrimitiveInput v q.primitive)
          (fun i => lowerWord C N v ctxAt (args i) (V.inputAt v _ q.primitive.property i) (h.2.2 i)))
          (finVar (V.partIPrimitiveInput v q.primitive) a.1)).totalValue (namedStructure C N c A) x a.2) =
      (A.primitive q.primitive.val q.index).run
        (fun a => (args a.1).run c (N.profile.restrict A) (writtenInputs v ctxAt x) a.2)
    simp only [finAssignment_finVar]
    exact congrArg (A.primitive q.primitive.val q.index).run (funext fun a =>
      congrFun (lowerWord_value C N v ctxAt c A x (args a.1)
        (V.inputAt v _ q.primitive.property a.1) (h.2.2 a.1)) a.2)
  | .add a b, h =>
    congrArg₂ (fun a b : T => a + b) (lowerScalar_value a h.1) (lowerScalar_value b h.2)
  | .mul a b, h =>
    congrArg₂ (fun a b : T => a * b) (lowerScalar_value a h.1) (lowerScalar_value b h.2)
  | .neg a, h => by
    change algebraMap R T (c (-1)) *
      (show T from (lowerScalar C N v ctxAt a h.2).totalValue (namedStructure C N c A) x) =
      -(a.run c (N.profile.restrict A) (writtenInputs v ctxAt x))
    simpa only [map_neg, map_one, neg_one_mul] using
      congrArg (fun z : T => -z) (lowerScalar_value a h.2)

variable (l : NativeLaw N.profile.signature k N.profile.quantityKind)
variable (h : ScalarLawCompiler.NativeOccursAt (V := V) N.profile.original v l)

/-- The actual positive equality Law uses native component applications
in the original variable context, at the declaration's vertex. -/
def nativeWrittenPartILaw : SHIGURE.Law (namedSignature C N v) :=
  let hs := ScalarLawCompiler.NativeOccursAt.writtenCompile (V := V) (kind := N.profile.quantityKind)
    N.profile.original v (l := l) h
  SHIGURE.Law.equality
    (lowerScalar C N v h.1 l.written.lhs hs.2.1)
    (lowerScalar C N v h.1 l.written.rhs hs.2.2)

/-- The same candidate's independent native conditions yield the actual
Part I required Law on the original named structure. -/
theorem nativeWrittenPartILaw_holds (hn : N.Holds c A)
    (i : Fin N.lawCount) (original : l = N.law i) :
    (nativeWrittenPartILaw C N v l h).Holds (namedStructure (T := T) C N c A) := by
  letI := c.toAlgebra
  have originalHolds : NativeTyping.RawHolds (N.profile.restrict A) N.profile.quantity_fixed l := by
    rw [original]
    exact hn.2 i
  have compiled := (NativeTyping.raw_iff (N.profile.restrict A) N.profile.quantity_fixed hn.1 l).mpr originalHolds
  have written := (l.written_holds_iff c (N.profile.restrict A) hn.1).mpr
    ((l.declared.compile_holds_iff c (N.profile.restrict A)).mp compiled)
  rw [nativeWrittenPartILaw, SHIGURE.Law.holds_equality_totalValue_iff]
  intro e
  rw [lowerScalar_value, lowerScalar_value]
  exact written T (writtenInputs v h.1 e)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
