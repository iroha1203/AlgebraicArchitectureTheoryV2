import Formal.SHIGURE.Part7.LocalReconstruction.SheafCarriers
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPredicates
import Formal.SHIGURE.Part2.Realizations.SheafStructures

/-! # Assembling primitive structures on a site (Theorem 22.2a)

## Implementation notes

The inputs are test carriers, transport tables and graph or membership
tables for every primitive. A partial operation consists of a domain table
and the graph on its satisfying sections. The graph has no entries at
undefined inputs. Dependent sums put this domain before its graph and
the carrier family before all primitive operations. Equivalences on these
sums handle the resulting changes of index in the inverse construction.

The product of the separate tables describes arbitrary mixed finite
queries. Each part can be restricted independently, and a mixed query
has a unique answer by restriction to its singleton slots.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory Opposite

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {σ : Signature.{u}}

/-- Finite primitive tables over a family of recovered carriers. -/
abbrev Entries (X : σ.SortType → Sheaf J (Type u)) :=
  (∀ f : σ.Total, SheafGraph (sheafTuple X (σ.totalArity f).inputs)
    (X (σ.totalArity f).output)) ×
  (∀ r : σ.Rel, Subtable (sheafTuple X (σ.relInputs r))) ×
  (∀ p : σ.Partial, Σ d : Subtable (sheafTuple X (σ.partialArity p).inputs),
    SheafGraph (Subtable.assemble d).toSheaf (X (σ.partialArity p).output)) ×
  (∀ q : σ.Quantity, SheafGraph (sheafTuple X (σ.quantityArity q).inputs)
    (X (σ.quantityArity q).output))

/-- Corresponding semantic data at fixed carriers, with each partial map paired
with the domain subsheaf on which it acts. -/
abbrev Interpretations (X : σ.SortType → Sheaf J (Type u)) :=
  (∀ f : σ.Total, sheafTuple X (σ.totalArity f).inputs ⟶ X (σ.totalArity f).output) ×
  (∀ r : σ.Rel, SheafPredicate (sheafTuple X (σ.relInputs r))) ×
  (∀ p : σ.Partial, Σ d : SheafPredicate (sheafTuple X (σ.partialArity p).inputs),
    d.toSheaf ⟶ X (σ.partialArity p).output) ×
  (∀ q : σ.Quantity, sheafTuple X (σ.quantityArity q).inputs ⟶ X (σ.quantityArity q).output)

/-- All primitive entries at fixed carriers correspond bijectively to their
interpretations, including the full dependence of partial values on domains. -/
def entriesEquiv (X : σ.SortType → Sheaf J (Type u)) :
    Entries (σ := σ) X ≃ Interpretations (σ := σ) X :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => (SheafGraph.equiv _ _).symm)
    (Equiv.prodCongr (Equiv.piCongrRight fun _ => Subtable.equiv _)
      (Equiv.prodCongr (Equiv.piCongrRight fun _ =>
        Equiv.sigmaCongr (Subtable.equiv _) fun _ => (SheafGraph.equiv _ _).symm)
        (Equiv.piCongrRight fun _ => (SheafGraph.equiv _ _).symm)))

/-- Reorder the data of a semantic structure, including all domain dependencies. -/
def interpretationsEquiv (σ : Signature.{u}) (J : GrothendieckTopology C) :
    (Σ X : σ.SortType → Sheaf J (Type u), Interpretations (σ := σ) X) ≃
      SheafStructure σ J where
  toFun a := ⟨a.1, a.2.1, a.2.2.1, fun p => (a.2.2.2.1 p).1, fun p => (a.2.2.2.1 p).2,
    a.2.2.2.2⟩
  invFun A := ⟨A.carrier, A.total, A.relation, fun p => ⟨A.partialDomain p, A.partialValue p⟩,
    A.quantity⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A local object of the sheaf presentation. A sort specifies only test
carriers and finite transport tables subject to the matching equations. -/
structure Diagram (σ : Signature.{u}) (J : GrothendieckTopology C) where
  /-- Primitive transport for each sort. -/
  sorts : σ.SortType → Carrier.{u} J
  /-- The primitive tables on the carriers just constructed. -/
  entries : Entries (σ := σ) fun s => Carrier.assemble (sorts s)

namespace Diagram

/-- A dependent pair spelling out the inputs to assembly. -/
def bundle (σ : Signature.{u}) (J : GrothendieckTopology C) :
    Diagram σ J ≃ Σ X : σ.SortType → Carrier.{u} J,
      Entries (σ := σ) fun s => Carrier.assemble (X s) where
  toFun A := ⟨A.sorts, A.entries⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Theorem 22.2a on objects. All matching data are used before any operation
is recovered. No law or splitting restriction has yet been imposed. -/
def equiv (σ : Signature.{u}) (J : GrothendieckTopology C) :
    Diagram σ J ≃ SheafStructure σ J :=
  (bundle σ J).trans ((Equiv.sigmaCongr (Equiv.piCongrRight fun _ => Carrier.equiv J)
    fun _ => entriesEquiv (σ := σ) _).trans (interpretationsEquiv σ J))

/-- Recover the operations and predicates on the recovered carriers. -/
def assemble (A : Diagram σ J) : SheafStructure σ J :=
  equiv σ J A

/-- Read the finite tables of all transports, operations and predicates. -/
def read (M : SheafStructure σ J) : Diagram σ J :=
  (equiv σ J).symm M

/-- Simplify `assemble (read M)` to the original sheaf structure `M`. -/
@[simp] theorem assemble_read (M : SheafStructure σ J) : assemble (read M) = M :=
  (equiv σ J).apply_symm_apply M

/-- Simplify `read (assemble A)` to the original diagram `A`. -/
@[simp] theorem read_assemble (A : Diagram σ J) : read (assemble A) = A :=
  (equiv σ J).symm_apply_apply A

variable (A : Diagram σ J)

/-- The carrier reconstructed at a sort. -/
abbrev carrier (s : σ.SortType) := Carrier.assemble (A.sorts s)

/-- The graph of a total operation. -/
abbrev total (f : σ.Total) := A.entries.1 f

/-- The table of a relation. -/
abbrev relation (r : σ.Rel) := A.entries.2.1 r

/-- The table of a partial domain. -/
abbrev domain (p : σ.Partial) := (A.entries.2.2.1 p).1

/-- The graph of a partial value on the domain reconstructed from the table. -/
abbrev partialValue (p : σ.Partial) := (A.entries.2.2.1 p).2

/-- The graph of a marked quantity. -/
abbrev quantity (q : σ.Quantity) := A.entries.2.2.2 q

/-- Transport is evaluated by the specified singleton output. -/
theorem carrier_map (s : σ.SortType) {U V : Cᵒᵖ} (f : U ⟶ V) (x : (A.sorts s).1 U) :
    (A.assemble.carrier s).val.map f x = (A.sorts s).2.val.value f x := rfl

/-- Each total operation is evaluated by graph lookup. -/
theorem total_app (f : σ.Total) (U : Cᵒᵖ)
    (x : (sheafTuple A.carrier (σ.totalArity f).inputs).val.obj U) :
    (A.assemble.total f).val.app U x = SheafGraph.value (A.total f) U x := rfl

/-- Relations use the given membership entries. -/
theorem relation_mem (r : σ.Rel) (U : Cᵒᵖ)
    (x : (sheafTuple A.carrier (σ.relInputs r)).val.obj U) :
    x ∈ (A.assemble.relation r).carrier.obj U ↔ Subtable.mem (A.relation r) U x := Iff.rfl

/-- Each partial operation has exactly the stipulated input domain. -/
theorem domain_mem (p : σ.Partial) (U : Cᵒᵖ)
    (x : (sheafTuple A.carrier (σ.partialArity p).inputs).val.obj U) :
    x ∈ (A.assemble.partialDomain p).carrier.obj U ↔ Subtable.mem (A.domain p) U x := Iff.rfl

/-- Values of partial operations are evaluated only on their specified domains. -/
theorem partialValue_app (p : σ.Partial) (U : Cᵒᵖ)
    (x : (Subtable.assemble (A.domain p)).toSheaf.val.obj U) :
    (A.assemble.partialValue p).val.app U x = SheafGraph.value (A.partialValue p) U x := rfl

/-- Each quantity is evaluated by its graph at the test object. -/
theorem quantity_app (q : σ.Quantity) (U : Cᵒᵖ)
    (x : (sheafTuple A.carrier (σ.quantityArity q).inputs).val.obj U) :
    (A.assemble.quantity q).val.app U x = SheafGraph.value (A.quantity q) U x := rfl

end Diagram

namespace FormulaSections

variable (A : SheafStructure σ J) {Γ : List σ.SortType}

/-- Falsehood has a section precisely on a test covered by the empty sieve. -/
theorem falsehood_iff (U : Cᵒᵖ) (x : (sheafTuple A.carrier Γ).val.obj U) :
    x ∈ (A.interpretFormula (.falsehood : Formula σ Γ)).carrier.obj U ↔
      (⊥ : Sieve U.unop) ∈ J U.unop := Iff.rfl

/-- Conjunction tests both subsheaves on the same section of the context. -/
theorem conj_iff (p q : Formula σ Γ) (U : Cᵒᵖ) (x : (sheafTuple A.carrier Γ).val.obj U) :
    x ∈ (A.interpretFormula (.conj p q)).carrier.obj U ↔
      x ∈ (A.interpretFormula p).carrier.obj U ∧ x ∈ (A.interpretFormula q).carrier.obj U :=
  SheafPredicate.mem_conj_iff (A.interpretFormula p) (A.interpretFormula q) U x

/-- For a disjunction the choice of disjunct can vary on a covering sieve. -/
theorem disj_iff (p q : Formula σ Γ) (U : Cᵒᵖ) (x : (sheafTuple A.carrier Γ).val.obj U) :
    x ∈ (A.interpretFormula (.disj p q)).carrier.obj U ↔
      ((A.interpretFormula p).carrier ⊔ (A.interpretFormula q).carrier).sieveOfSection x ∈
        J U.unop :=
  SheafPredicate.mem_disj_iff (A.interpretFormula p) (A.interpretFormula q) U x

/-- Local witnesses are sections of the extended context projecting to each restriction. -/
theorem ex_iff {s : σ.SortType} (p : Formula σ (s :: Γ)) (U : Cᵒᵖ)
    (x : (sheafTuple A.carrier Γ).val.obj U) :
    x ∈ (A.interpretFormula (.ex p)).carrier.obj U ↔
      (Subfunctor.range ((A.interpretFormula p).carrier.ι ≫
        (sheafTupleRename A.carrier (Γ := Γ) (Δ := s :: Γ) (fun i => .there i)).val)
      ).sieveOfSection x ∈ J U.unop :=
  SheafPredicate.mem_existsAlong_iff
    (sheafTupleRename A.carrier (fun i => .there i)) (A.interpretFormula p) U x

end FormulaSections

end

end SHIGURE.Reconstruction.SheafTables
