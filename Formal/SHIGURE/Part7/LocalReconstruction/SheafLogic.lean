import Formal.SHIGURE.Part7.LocalReconstruction.SheafStructures
import Formal.SHIGURE.Part7.LocalReconstruction.SheafGraphExamples

/-! # Local formula evaluation on sheaf tables (Theorem 22.2a)

## Implementation notes

Evaluate primitive atoms at the actual table entries. The clauses for
disjunction and existence use covering sieves, allowing both the disjunct
and the witness to vary from one restriction to the next. A witness is an
extended assignment with specified projection. The recursion also handles
tests on which the empty sieve covers.

The induction identifies the satisfying assignments at every test. This
determines the whole predicate and gives both implications for Laws.
The product ring test uses the section recovered from its finite graph.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory Opposite

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {σ : Signature.{u}}

/-- A test property holds on all the pieces of some covering sieve. -/
def Covered (J : GrothendieckTopology C) (U : Cᵒᵖ) (P : ∀ V : C, (V ⟶ U.unop) → Prop) : Prop :=
  ∃ S : Sieve U.unop, S ∈ J U.unop ∧ ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → P V f

/-- A property describing a sieve holds locally exactly when this sieve covers. -/
theorem covered_iff {U : Cᵒᵖ} {P : ∀ V : C, (V ⟶ U.unop) → Prop} (S : Sieve U.unop)
    (h : ∀ (V : C) (f : V ⟶ U.unop), P V f ↔ S f) :
    Covered J U P ↔ S ∈ J U.unop := by
  constructor
  · rintro ⟨T, ht, hp⟩
    exact J.superset_covering (by intro V f hf; exact (h V f).mp (hp f hf)) ht
  · exact fun hs => ⟨S, hs, fun V f hf => (h V f).mpr hf⟩

namespace Diagram

variable (A : Diagram σ J) {Γ : List σ.SortType}

/-- Test sections of a context are tuples of the specified carrier sections. -/
abbrev Sections (Γ : List σ.SortType) (U : Cᵒᵖ) := (sheafTuple A.carrier Γ).val.obj U

/-- The tuple of input sections at an occurrence of a primitive symbol. -/
abbrev arguments {Δ : List σ.SortType} (ρ : Renaming Δ Γ) (U : Cᵒᵖ) (x : A.Sections Γ U) :=
  (sheafTupleRename A.carrier ρ).val.app U x

/-- Test an atom using equality and membership in the finite tables alone. -/
def atom (U : Cᵒᵖ) (x : A.Sections Γ U) : Atomic σ Γ → Prop
  | .eq a b => x.get a = x.get b
  | .rel r t => Subtable.mem (A.relation r) U (A.arguments t U x)
  | .domain p t => Subtable.mem (A.domain p) U (A.arguments t U x)
  | .graph (.total f) t y => (A.total f).val.graph U (A.arguments t U x) (x.get y)
  | .graph (.partialOp p) t y =>
      ∃ h : Subtable.mem (A.domain p) U (A.arguments t U x),
        (A.partialValue p).val.graph U ⟨A.arguments t U x, h⟩ (x.get y)
  | .graph (.quantity q) t y => (A.quantity q).val.graph U (A.arguments t U x) (x.get y)

/-- Agreement on all primitive atoms, including the domain condition in a partial graph. -/
theorem atom_iff (U : Cᵒᵖ) (x : A.Sections Γ U) (a : Atomic σ Γ) :
    A.atom U x a ↔ x ∈ (A.assemble.interpretAtom a).carrier.obj U := by
  cases a with
  | eq => exact Iff.rfl
  | rel => exact Iff.rfl
  | domain => exact Iff.rfl
  | graph o t y =>
    cases o with
    | total f => exact SheafGraph.mem_iff (A.total f) U (A.arguments t U x) (x.get y)
    | quantity q => exact SheafGraph.mem_iff (A.quantity q) U (A.arguments t U x) (x.get y)
    | partialOp p =>
      refine Iff.trans ?_ (A.assemble.mem_partialGraph_iff p t y U x).symm
      exact exists_congr fun h =>
        SheafGraph.mem_iff (A.partialValue p) U ⟨A.arguments t U x, h⟩ (x.get y)

/-- Local positive logic evaluated recursively from the finite table atoms. -/
def formula : {Γ : List σ.SortType} → Formula σ Γ → ∀ U : Cᵒᵖ, A.Sections Γ U → Prop
  | _, .atom a => fun U x => A.atom U x a
  | _, .truth => fun _ _ => True
  | _, .falsehood => fun U _ => Covered J U fun _ _ => False
  | _, .conj a b => fun U x => formula a U x ∧ formula b U x
  | Γ, .disj a b => fun U x => Covered J U fun V f =>
      let y := (sheafTuple A.carrier Γ).val.map f.op x
      formula a (op V) y ∨ formula b (op V) y
  | Γ, .ex (s := s) a => fun U x => Covered J U fun V f =>
      ∃ y : A.Sections (s :: Γ) (op V), formula a (op V) y ∧
        A.arguments (fun i => .there i) (op V) y = (sheafTuple A.carrier Γ).val.map f.op x

/-- Theorem 22.2a. Structural induction on formulas gives equality at every test,
with a covering family for the disjunction and existential clauses. -/
theorem formula_iff (p : Formula σ Γ) (U : Cᵒᵖ) (x : A.Sections Γ U) :
    A.formula p U x ↔ x ∈ (A.assemble.interpretFormula p).carrier.obj U := by
  induction p generalizing U with
  | atom a => exact A.atom_iff U x a
  | truth => exact ⟨fun _ => SheafPredicate.mem_truth _ _, fun _ => trivial⟩
  | falsehood =>
    rw [formula, FormulaSections.falsehood_iff]
    exact covered_iff _ fun _ _ => Iff.rfl
  | conj a b ia ib =>
    rw [formula, FormulaSections.conj_iff]
    exact and_congr (ia U x) (ib U x)
  | disj a b ia ib =>
    rw [formula, FormulaSections.disj_iff]
    apply covered_iff
    intro V f
    exact or_congr (ia (op V) _) (ib (op V) _)
  | ex a ih =>
    rw [formula, FormulaSections.ex_iff]
    apply covered_iff
    intro V f
    constructor
    · rintro ⟨y, hy, e⟩
      exact ⟨⟨y, (ih (op V) y).mp hy⟩, e⟩
    · rintro ⟨y, e⟩
      exact ⟨y.val, (ih (op V) y.val).mpr y.property, e⟩

/-- The recursive reading gives the entire interpretation subsheaf. -/
theorem formula_predicate (p : Formula σ Γ) {P : SheafPredicate (sheafTuple A.carrier Γ)}
    (h : ∀ U x, x ∈ P.carrier.obj U ↔ A.formula p U x) :
    P = A.assemble.interpretFormula p :=
  Subtable.predicate_ext fun U x => (h U x).trans (A.formula_iff p U x)

/-- Implication of the two table predicates at every test. -/
def holds (l : Law σ) : Prop :=
  ∀ U (x : A.Sections l.context U), A.formula l.input U x → A.formula l.conclusion U x

/-- Theorem 22.2a. Assembly preserves and reflects Law inclusion. -/
theorem holds_iff (l : Law σ) : A.holds l ↔ A.assemble.holdsLaw l := by
  rw [holds, SheafStructure.holdsLaw_iff]
  exact forall_congr' fun U => forall_congr' fun x =>
    imp_congr (A.formula_iff l.input U x) (A.formula_iff l.conclusion U x)

/-- Reading a structure also preserves and reflects every Law. -/
theorem read_holds_iff (M : SheafStructure σ J) (l : Law σ) :
    (read M).holds l ↔ M.holdsLaw l := by
  rw [holds_iff, assemble_read]

open AlgebraicGeometry SHIGURE.Copying SheafExamples

/-- The product spectrum supplies a genuine table assignment on which the
local disjunction holds and both individual assertions fail globally. -/
theorem product_test (k : Type u) [CommRing k] [Nontrivial k] :
    let M := constantStructure (productSpectrum k) twoValueStructure
    ∃ A : Diagram _ _, A.assemble = M ∧
      ∃ x : A.Sections [PUnit.unit] (whole k), A.formula twoValueLaw.conclusion (whole k) x ∧
        ∀ b, ¬ A.formula (equalDesignated b) (whole k) x := by
  intro M
  refine ⟨read M, assemble_read M, ?_⟩
  have h : ∃ x : (sheafTuple (read M).assemble.carrier [PUnit.unit]).val.obj (whole k),
      x ∈ ((read M).assemble.interpretFormula twoValueLaw.conclusion).carrier.obj (whole k) ∧
        ∀ b, x ∉ ((read M).assemble.interpretFormula (equalDesignated b)).carrier.obj (whole k) := by
    rw [assemble_read]
    exact ⟨_, local_disjunction k⟩
  obtain ⟨x, hx, hn⟩ := h
  exact ⟨x, ((read M).formula_iff _ _ _).mpr hx,
    fun b hb => hn b (((read M).formula_iff _ _ _).mp hb)⟩

end Diagram

end

end SHIGURE.Reconstruction.SheafTables
