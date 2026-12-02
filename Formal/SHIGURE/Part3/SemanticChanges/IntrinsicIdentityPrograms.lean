import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicPrimitivePrograms
import Formal.SHIGURE.Part3.SemanticChanges.WrittenStageComputations
import Formal.SHIGURE.Part1.CompositionComparison

/-!
# Identity translations at the actual primitive diagrams

The original primitive application uses its complete operand word. Its
named relation and guard use the primitive mono itself. Transporting these
computations through the mapping of identity on each sort forms all five
families of the identity interpretation on every target model.
-/

open CategoryTheory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open ProgramTerm

namespace Intrinsic

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable (M : WrittenStage.Mode.{u,v,w,t,h,d,hp,dp} r B)

/-- The totality witness for a named total operation comes from its own arrow. -/
def TotalProgram.namedTotal (f : S.Total) : TotalProgram M (Term.primitive (.total f)) where
  graph := WrittenStage.primitive r B (.total f)
  evaluated := WrittenStage.foldTerm_primitive M _
  defined := ⟨r.total B f, Category.id_comp _⟩

/-- A named quantity is defined at the identity input by its declared value arrow. -/
def TotalProgram.namedQuantity (q : S.Quantity) : TotalProgram M (Term.primitive (.quantity q)) where
  graph := WrittenStage.primitive r B (.quantity q)
  evaluated := WrittenStage.foldTerm_primitive M _
  defined := ⟨r.quantity B q, Category.id_comp _⟩

/-- A partial primitive whose actual guard covers the identity gives a total program. -/
def TotalProgram.ofFullDomain (p : S.Partial) [IsIso (r.domain B p).arrow] :
    TotalProgram M (Term.primitive (.partialOp p)) where
  graph := WrittenStage.primitive r B (.partialOp p)
  evaluated := WrittenStage.foldTerm_primitive M _
  defined := ⟨inv (r.domain B p).arrow ≫ r.partialValue B p, inv (r.domain B p).arrow,
    IsIso.inv_hom_id _, rfl⟩

/-- The named relation is presented by the original model mono. -/
def PredicateProgram.namedRelation (j : S.Rel) :
    PredicateProgram M (.atom (.rel j (fun i => i))) where
  sieve := StageValue.monoSieve (r.relation B j)
  evaluated := WrittenStage.foldFormula_relation M j
  presentation := StageValue.monoPresentation _

/-- The named guard is presented by the designated domain of this partial primitive. -/
def PredicateProgram.namedDomain (p : S.Partial) :
    PredicateProgram M (.atom (.domain p (fun i => i))) where
  sieve := StageValue.monoSieve (r.domain B p)
  evaluated := WrittenStage.foldFormula_domain M p
  presentation := StageValue.monoPresentation _

/-- Each factorization through the named guard gives its value by the original partial arrow. -/
def PartialProgram.namedPartial (p : S.Partial) :
    PartialProgram M (Term.primitive (.partialOp p)) (StageValue.monoSieve (r.domain B p)) where
  graph := WrittenStage.primitive r B (.partialOp p)
  evaluated := WrittenStage.foldTerm_primitive M _
  forward := by
    rintro _ _ ⟨k, hk⟩
    exact ⟨k ≫ r.partialValue B p, k, hk, rfl⟩
  backward := by
    rintro _ _ ⟨_, k, hk, _⟩
    exact ⟨k, hk⟩

/-- The sole variable of a unary profile determines the rule's designated coordinate. -/
theorem Total.here_eq {s : S.SortType} {f} (hf : Total M (.var (.here : Var [s] s)) f) :
    f = (r.unaryIso s).hom.app (r.carrier B) := by
  apply hf.unique
  exact ⟨_, WrittenStage.foldTerm_here M s, Category.id_comp _⟩

/-- A named total primitive reads the original arrow even after generic-value extraction. -/
theorem TotalProgram.read_namedTotal (j : S.Total) :
    ((TotalProgram.namedTotal M j).read).val = r.total B j :=
  ((TotalProgram.namedTotal M j).read).property.unique
    ⟨_, WrittenStage.foldTerm_primitive M (.total j), Category.id_comp _⟩

/-- A named quantity reads its actual value on the original input. -/
theorem TotalProgram.read_namedQuantity (q : S.Quantity) :
    ((TotalProgram.namedQuantity M q).read).val = r.quantity B q :=
  ((TotalProgram.namedQuantity M q).read).property.unique
    ⟨_, WrittenStage.foldTerm_primitive M (.quantity q), Category.id_comp _⟩

/-- On its displayed primitive domain the recovered value is the original partial arrow. -/
theorem PartialProgram.read_namedPartial (p : S.Partial) :
    ((PartialProgram.namedPartial M p).read (PredicateProgram.namedDomain M p).presentation).val =
      r.partialValue B p := by
  let f := (PartialProgram.namedPartial M p).read (PredicateProgram.namedDomain M p).presentation
  exact (AmbientPartial.val_eq_of_stageGraph_iff (r.domain B p) f.val (r.partialValue B p) fun _ x y =>
    (f.property.holds_iff (WrittenStage.foldTerm_primitive M (.partialOp p)) x y).symm)

end Intrinsic

variable {T : Theory.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} T.signature C O} {B : O}
variable (M : WrittenStage.Mode.{u,v,w,t,h,d,hp,dp} r B)

/-- Transport a computation through the identity interpretation's literal retyping of its context. -/
private def atIdentity {K : Type u} (Γ : List K)
    (P : (Δ : List K) → Renaming Γ Δ → Type*) (base : P Γ (fun i => i)) :
    P (Γ.map id) (fun i => i.mapSorts id) := by
  rw [Renaming.mapSorts_id_eq_castContext]
  have transport (Δ : List K) (h : Γ = Δ) : P Δ (Renaming.castContext h) := by
    cases h
    exact base
  exact transport _ _

/-- Retype the named total computation with its original definedness witness. -/
private def identityTotal (op : Operation T.signature)
    (base : Intrinsic.TotalProgram M (Term.primitive op)) :
    Intrinsic.TotalProgram M ((Interpretation.identity T).translation.operation op) :=
  atIdentity op.arity.inputs (fun Δ ρ => Intrinsic.TotalProgram M
    (.app op (fun i => .var (ρ i)) : Term T.signature Δ op.arity.output)) base

/-- Retype the original relation with its chosen satisfaction mono. -/
private def identityRelation (j : T.signature.Rel) :
    Intrinsic.PredicateProgram M ((Interpretation.identity T).translation.relation j) :=
  atIdentity (T.signature.relInputs j) (fun Δ ρ => Intrinsic.PredicateProgram M
    (.atom (.rel j ρ) : Formula T.signature Δ)) (Intrinsic.PredicateProgram.namedRelation M j)

/-- Retype the guard and the computation on that same guard together. -/
private def identityPartial (p : T.signature.Partial) :
    (dom : Intrinsic.PredicateProgram M ((Interpretation.identity T).translation.partialDomain p)) ×
    Intrinsic.PartialProgram M ((Interpretation.identity T).translation.operation (.partialOp p)) dom.sieve :=
  atIdentity (T.signature.partialArity p).inputs (fun Δ ρ =>
    (dom : Intrinsic.PredicateProgram M (.atom (.domain p ρ) : Formula T.signature Δ)) ×
    Intrinsic.PartialProgram M (.app (.partialOp p) (fun i => .var (ρ i)) : Term T.signature Δ _) dom.sieve)
    ⟨Intrinsic.PredicateProgram.namedDomain M p, Intrinsic.PartialProgram.namedPartial M p⟩

/-- All five declarations of the identity interpretation are formed in every fixed mode. -/
def IntrinsicProgramRealization.identityWith :
    IntrinsicProgramRealization.{u,v,w,t,h,d,hp,dp} r (Interpretation.identity T) B where
  structural := M
  totalProgram f := identityTotal M (.total f) (Intrinsic.TotalProgram.namedTotal M f)
  relationProgram := identityRelation M
  domainProgram p := (identityPartial M p).1
  partialProgram p := (identityPartial M p).2
  quantityProgram q := identityTotal M (.quantity q) (Intrinsic.TotalProgram.namedQuantity M q)

/-- The identity at an arbitrary model uses the ordered input and its primitive declarations. -/
def IntrinsicProgramRealization.identity (r : StructureRule.{u,v,w,t,h,d} T.signature C O) (B : O) :
    IntrinsicProgramRealization.{u,v,w,t,h,d,hp,dp} r (Interpretation.identity T) B :=
  IntrinsicProgramRealization.identityWith (WrittenStage.Mode.ordered (Intrinsic.ordered r B))

/-- The identity uses the same fixed evaluator as every other incoming interpretation. -/
theorem IntrinsicProgramRealization.identityWith_structural :
    (IntrinsicProgramRealization.identityWith M).structural = M := rfl

end SHIGURE.SemanticChanges.CanonicalPrimitive
