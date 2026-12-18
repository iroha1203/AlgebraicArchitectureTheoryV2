import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.List.Pi
import Mathlib.Data.List.ProdSigma
import Formal.SHIGURE.Part6.PartialPresentations.World

/-! # Finite table search space for Theorem 18.3 (1)

## Implementation notes

A search returning a completion needs an ordered traversal. We retain the
input lists with their coverage proofs because `Finset.toList` is
noncomputable. Repetitions are harmless, and `List.pi` needs decidable
equality only on the indices. This avoids comparing whole tables or
requiring an ordering or equality test on the slot values.

The tuple lists in Chapter 17 presuppose a system of occurrences and
its records. Here only the carriers are given. We use the same Part 1
head and tail decomposition, with a singleton for the empty arity.
Each signature symbol supplies its own finite input list, so there is
no need to traverse the set of sorts separately.
-/

namespace SHIGURE.Observation

universe u v

/-- A finite input or search result for Theorem 18.3, with an explicit
order in which to try candidates. -/
@[ext] structure Enumeration (α : Type u) where
  /-- Search order, allowing repetitions. -/
  values : List α
  /-- Exhaustiveness, including the case of an empty search space. -/
  complete : ∀ x, x ∈ values

namespace Enumeration

variable {α : Type u} {β : Type v}

/-- Forget the traversal order when equality permits removing duplicates. -/
def fintype (e : Enumeration α) [DecidableEq α] : Fintype α :=
  ⟨e.values.toFinset, fun x => List.mem_toFinset.mpr (e.complete x)⟩

/-- Combine independent choices for Theorem 18.3. -/
private def prod (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) :=
  ⟨a.values.product b.values, fun p => List.mem_product.mpr ⟨a.complete p.1, b.complete p.2⟩⟩

/-- Convert Cartesian products back into Part 1 assignments or worlds. -/
private def ofEquiv (a : Enumeration α) (e : α ≃ β) : Enumeration β :=
  ⟨a.values.map e, fun b => List.mem_map.mpr ⟨e.symm b, a.complete _, e.apply_symm_apply b⟩⟩

/-- The extra choice is absence of a partial output, even if the carrier is empty. -/
private def option (a : Enumeration α) : Enumeration (Option α) where
  values := none :: a.values.map some
  complete
    | none => .head _
    | some x => .tail _ (List.mem_map_of_mem (a.complete x))

/-- Traverse all dependent tables. Membership proofs supply the domain
of every lookup, so no default value is needed at any index. -/
def pi {Y : α → Type v} (a : Enumeration α) [DecidableEq α]
    (b : ∀ x, Enumeration (Y x)) : Enumeration (∀ x, Y x) where
  values := (a.values.pi fun x => (b x).values).map fun f x => f x (a.complete x)
  complete f := List.mem_map.mpr ⟨fun x _ => f x,
    (List.mem_pi _ _).mpr (fun x _ => (b x).complete _), rfl⟩

end Enumeration

variable {σ : Signature.{u}}

/-- Effective finite data of Theorem 18.3 (1). Equality is used to index
tables by symbols, argument tuples and slot names. -/
structure Frame.FiniteData (F : Frame σ) where
  /-- Finite carriers, including those fixed in advance. -/
  carrier : ∀ s, Enumeration (F.carrier s)
  /-- Component equality for table lookups. -/
  carrierEq : ∀ s, DecidableEq (F.carrier s)
  /-- Total operation symbols. -/
  total : Enumeration σ.Total
  /-- Equality of total operation names. -/
  totalEq : DecidableEq σ.Total
  /-- Relation symbols. -/
  relation : Enumeration σ.Rel
  /-- Equality of relation names. -/
  relationEq : DecidableEq σ.Rel
  /-- Partial operation symbols. -/
  partialOp : Enumeration σ.Partial
  /-- Equality of partial operation names. -/
  partialOpEq : DecidableEq σ.Partial
  /-- Quantity symbols. -/
  quantity : Enumeration σ.Quantity
  /-- Equality of quantity names. -/
  quantityEq : DecidableEq σ.Quantity
  /-- All names of shared slots. -/
  slot : Enumeration F.Slot
  /-- Equality of slot names. -/
  slotEq : DecidableEq F.Slot
  /-- Allowed values, separately for each name. -/
  value : ∀ ξ, Enumeration (F.Value ξ)

namespace Frame.FiniteData

variable {F : Frame σ}

/-- Split a nonempty context by position, retaining repeated sorts. -/
private def consEquiv (s : σ.SortType) (Γ : List σ.SortType) :
    F.carrier s × Assignment F.carrier Γ ≃ Assignment F.carrier (s :: Γ) where
  toFun a := .cons a.1 a.2
  invFun a := (a.head, a.tail)
  left_inv _ := rfl
  right_inv := Assignment.cons_head_tail

variable (d : F.FiniteData)

/-- Exhaust the argument tuples of a symbol directly from its carriers. -/
def tuples : (Γ : List σ.SortType) → Enumeration (Assignment F.carrier Γ)
  | [] => ⟨[.empty], fun x => List.mem_singleton.mpr x.eq_empty⟩
  | s :: Γ => ((d.carrier s).prod (tuples Γ)).ofEquiv (consEquiv s Γ)

/-- Table lookup compares exactly the positions of the input context. -/
def tupleEq : (Γ : List σ.SortType) → DecidableEq (Assignment F.carrier Γ)
  | [] => fun x y => isTrue (x.eq_empty.trans y.eq_empty.symm)
  | s :: Γ =>
    letI := d.carrierEq s
    letI := tupleEq Γ
    (consEquiv (F := F) s Γ).symm.decidableEq

/-- Theorem 18.3 (1), enumeration before testing the structural constraints.
Every table already satisfies (1.1) by `World.graph_laws`. The field
`Enumeration.complete` covers every world, including all slot assignments. -/
def worlds : Enumeration (World F) :=
  letI := d.totalEq
  letI := d.relationEq
  letI := d.partialOpEq
  letI := d.quantityEq
  letI := d.slotEq
  letI := d.tupleEq
  let total := d.total.pi fun f => (d.tuples (σ.totalArity f).inputs).pi fun _ =>
    d.carrier (σ.totalArity f).output
  let relation := d.relation.pi fun r => (d.tuples (σ.relInputs r)).pi fun _ =>
    (⟨[false, true], by intro b; cases b <;> simp⟩ : Enumeration Bool)
  let partialOp := d.partialOp.pi fun p => (d.tuples (σ.partialArity p).inputs).pi fun _ =>
    (d.carrier (σ.partialArity p).output).option
  let quantity := d.quantity.pi fun q => (d.tuples (σ.quantityArity q).inputs).pi fun _ =>
    d.carrier (σ.quantityArity q).output
  let slot := d.slot.pi d.value
  (total.prod (relation.prod (partialOp.prod (quantity.prod slot)))).ofEquiv
    { toFun := fun ⟨t, r, p, q, z⟩ => ⟨t, r, p, q, z⟩
      invFun := fun w => (w.total, w.relation, w.partialOp, w.quantity, w.slot)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Frame.FiniteData
end SHIGURE.Observation
