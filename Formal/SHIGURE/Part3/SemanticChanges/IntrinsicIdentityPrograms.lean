import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicPrimitivePrograms
import Formal.SHIGURE.Part1.CompositionComparison

/-!
# Identity programs on every model

The identity interpretation retypes each original input list by mapping the
identity over its sorts. Transport along this equality preserves the actual
operations, the predicate monos and the value on the displayed partial domain.
No structural copying or tuple probes are used.
-/

open CategoryTheory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

variable {T : Theory.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} T.signature C O} {B : O}
variable (F : Intrinsic.Structure.{u,v,w,t,h,d,hp,dp} r B)

/-- Transport a typed meaning through the literal context retyping of the
Part I identity. The occurrence map agrees with ordinary equality transport. -/
private def atIdentity {K : Type u} (Γ : List K)
    (P : (Δ : List K) → Renaming Γ Δ → Type*) (base : P Γ (fun i => i)) :
    P (Γ.map id) (fun i => i.mapSorts id) := by
  rw [Renaming.mapSorts_id_eq_castContext]
  have transport (Δ : List K) (h : Γ = Δ) : P Δ (Renaming.castContext h) := by
    cases h
    exact base
  exact transport _ _

/-- Retype the original operation, keeping its ambient value. -/
private def identityTotal (op : Operation T.signature)
    (base : {f // Intrinsic.Total F (Term.primitive op) f}) :
    {f // Intrinsic.Total F ((Interpretation.identity T).translation.operation op) f} :=
  atIdentity op.arity.inputs (fun Δ ρ => {f // Intrinsic.Total F
    (.app op (fun i => .var (ρ i)) : Term T.signature Δ op.arity.output) f}) base

/-- Retype the original relation on its designated mono. -/
private def identityRelation (s : T.signature.Rel) :
    {m // Intrinsic.Predicate F
      ((Interpretation.identity T).translation.relation s) m} :=
  atIdentity (T.signature.relInputs s) (fun Δ ρ => {m // Intrinsic.Predicate F
    (.atom (.rel s ρ) : Formula T.signature Δ) m}) ⟨_, .namedRelation s⟩

/-- Retype the domain and the partial arrow together so they share the
same displayed subobject after the identity context transport. -/
private def identityPartial (p : T.signature.Partial) :
    (dom : {m // Intrinsic.Predicate F
      ((Interpretation.identity T).translation.partialDomain p) m}) ×
    {g // Intrinsic.Guarded F ((Interpretation.identity T).translation.operation (.partialOp p)) dom.val g} :=
  atIdentity (T.signature.partialArity p).inputs (fun Δ ρ =>
    (dom : {m // Intrinsic.Predicate F (.atom (.domain p ρ) : Formula T.signature Δ) m}) ×
    {g // Intrinsic.Guarded F
      (.app (.partialOp p) (fun i => .var (ρ i)) : Term T.signature Δ _) dom.val g})
    ⟨⟨_, .namedDomain p⟩, ⟨_, .primitive p⟩⟩

/-- Every model of every mode realizes the identity interpretation with
all its primitive declarations and the distinguished partial values. -/
def IntrinsicProgramRealization.identityWith :
    IntrinsicProgramRealization.{u,v,w,t,h,d,hp,dp} r (Interpretation.identity T) B where
  structural := F
  total f := identityTotal F (.total f) ⟨_, .total f⟩
  relation := identityRelation F
  domain p := (identityPartial F p).1
  partialValue p := (identityPartial F p).2
  quantity q := identityTotal F (.quantity q) ⟨_, .quantity q⟩

/-- The ordered identity on an arbitrary model requires no extra structural
operations or probing convention. -/
def IntrinsicProgramRealization.identity (r : StructureRule.{u,v,w,t,h,d} T.signature C O) (B : O) :
    IntrinsicProgramRealization.{u,v,w,t,h,d,hp,dp} r (Interpretation.identity T) B :=
  IntrinsicProgramRealization.identityWith (Intrinsic.ordered r B)

/-- The identity keeps the very structural choice made once for this model. -/
theorem IntrinsicProgramRealization.identityWith_structural :
    (IntrinsicProgramRealization.identityWith F).structural = F := rfl

end SHIGURE.SemanticChanges.CanonicalPrimitive
