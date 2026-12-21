import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFields
import Formal.SHIGURE.Part7.FiniteDetermination.UnaryPowers

/-! # Written interpretations in the raw records of Setting 22.4

## Implementation notes

Read the graph on sorts first. It determines the contexts in which the
replacement terms and formulas can be written. Those entries in turn
determine the sequents indexing the five families of derivation trees
of Definition 1.9. Each tree is data in Part 1, so mere derivability
would lose information. We keep the representative even when comparisons
of records only require equality of the represented theory arrows.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Fields

open Geometry

/-- At a specified retyping, the translation in Definition 1.9 has three
independent blocks of syntax, one entry for each source declaration. -/
private def replacements (σ τ : Signature.{u}) (f : σ.SortType → τ.SortType) :
    Rows.{u,u} (Translation σ τ f) :=
  let ops := Rows.entries fun o : Operation σ =>
    Term τ (o.arity.inputs.map f) (f o.arity.output)
  let rel := Rows.entries fun r : σ.Rel => Formula τ ((σ.relInputs r).map f)
  let dom := Rows.entries fun p : σ.Partial => Formula τ ((σ.partialArity p).inputs.map f)
  (ops.pair (rel.pair dom)).pack
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun w => (w.operation, w.relation, w.partialDomain)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Setting 22.4. Reconstruct the actual interpretation, with independently
recorded words and derivations, before testing any endpoint or state map. -/
def words (S T : Theory.{u}) : Rows.{u,u} (Interpretation S T) :=
  ((Rows.graph S.signature.SortType T.signature.SortType).next fun f =>
    (replacements S.signature T.signature f).next fun w =>
      let total := Rows.entries fun a : S.signature.Total =>
        Derivation T .truth (w.operation (.total a)).defined
      let quantity := Rows.entries fun q : S.signature.Quantity =>
        Derivation T .truth (w.operation (.quantity q)).defined
      let forward := Rows.entries fun p : S.signature.Partial =>
        Derivation T (w.partialDomain p) (w.operation (.partialOp p)).defined
      let backward := Rows.entries fun p : S.signature.Partial =>
        Derivation T (w.operation (.partialOp p)).defined (w.partialDomain p)
      let laws := Rows.entries fun n : S.LawName =>
        Derivation T (w.formula (S.law n).input) (w.formula (S.law n).conclusion)
      (total.pair quantity).pair ((forward.pair backward).pair laws)).pack
    { toFun := fun t =>
        let d := t.2.2
        ⟨t.1, t.2.1, d.1.1, d.1.2, d.2.1.1, d.2.1.2, d.2.2⟩
      invFun := fun i => ⟨i.onSort, i.translation, (i.total, i.quantity),
        (i.partialDefined, i.definedPartial), i.preserves⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {S T : Theory.{u}}

/-- The graph of the sort assignment in Setting 22.4 determines the
sort of each output before any state values are supplied. -/
theorem words_sort_graph (t : (words S T).Data) (s r) :
    MapTable.graph t.1 () s r ↔ ((words S T).assemble t).onSort s = r :=
  FunctionGraph.mem_iff t.1 s r

/-- Each family of replacements is recovered as the written syntax,
also for partial operations with a separately specified domain. -/
theorem words_translation (t : (words S T).Data) :
    ((words S T).assemble t).translation =
      ⟨t.2.1.1.value, t.2.1.2.1.value, t.2.1.2.2.value⟩ := rfl

/-- All five families in Definition 1.9 recover the selected derivations,
including both implications for every partial domain. -/
theorem words_derivations (t : (words S T).Data) :
    let i := (words S T).assemble t
    let d := t.2.2
    i.total = d.1.1.value ∧ i.quantity = d.1.2.value ∧
      i.partialDefined = d.2.1.1.value ∧ i.definedPartial = d.2.1.2.value ∧
      i.preserves = d.2.2.value :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

open Chapter2.IdempotentSwap FiniteDetermination.UnaryPowers

/-- The singleton in §22.2 has identical state graphs at every exponent.
The translation tables in Setting 22.4 still distinguish those exponents. -/
theorem words_power_test {m n : ℕ} (h : m ≠ n) :
    (∀ x y : Unit, graph id m x y ↔ graph id n x y) ∧
    (words unrestricted unrestricted).assemble.symm (interpretation m) ≠
      (words unrestricted unrestricted).assemble.symm (interpretation n) :=
  ⟨singleton m n, fun e => h (interpretation_injective
    ((words unrestricted unrestricted).assemble.symm.injective e))⟩

end SHIGURE.Reconstruction.Relative.Fields
