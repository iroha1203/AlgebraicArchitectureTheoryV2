import Formal.SHIGURE.Part6.OverwritePareto.Network.Laws
import Mathlib.Data.Fintype.Sigma

/-! # The named edges in Examples 21.29 and 21.33

## Implementation notes

A scoped quiver on a singleton has exactly two distinct parallel loops.
The same labels can be traversed in succession or placed on different
faces. Each model below has the empty fixed part and no three-cells,
so all reference parameters are allowed before solving the face laws.
-/

namespace SHIGURE.Ariadne.Overwrite
open Quiver Network

/-- The quiver of two independently named loops. -/
scoped instance loops : Quiver.{0} Unit := ⟨fun _ _ => Bool⟩

/-- Equality of loop labels is decidable directly from their boolean names. -/
scoped instance loopDecidable (x y : Unit) : DecidableEq (x ⟶ y) :=
  inferInstanceAs (DecidableEq Bool)

/-- Both labels are explicitly enumerable. -/
scoped instance loopFinite (x y : Unit) : Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype Bool)

/-- The first edge in Examples 21.29 and 21.33. -/
def f : Edge Unit := ⟨(),(),false⟩

/-- The second edge, distinct even though its two endpoints agree with the first. -/
def g : Edge Unit := ⟨(),(),true⟩

/-- The two names are distinct. -/
theorem f_ne_g : f ≠ g := by decide

/-- Exhaustion of the primitive operation names. -/
theorem edge_cases (e : Edge Unit) : e = f ∨ e = g := by
  obtain ⟨⟨⟩,⟨⟩,e⟩ := e
  change Bool at e
  cases e
  · exact .inl rfl
  · exact .inr rfl

/-- Empty designation, where every actual operation is retained. -/
def noneSet : Finset (Edge Unit) := ∅

/-- The designation writing just the first edge. -/
def first : Finset (Edge Unit) := {f}

/-- The designation writing just the second edge. -/
def second : Finset (Edge Unit) := {g}

/-- Both named edges are overwritten. -/
def both : Finset (Edge Unit) := {f,g}

/-- The unique numerical column of the first designation. -/
def fv : ↥first := ⟨f, by decide⟩

/-- The unique numerical column of the second designation. -/
def gv : ↥second := ⟨g, by decide⟩

/-- The first column when writing both edges. -/
def fb : ↥both := ⟨f, by decide⟩

/-- The second column when writing both edges. -/
def gb : ↥both := ⟨g, by decide⟩

/-- The first designation is contained in the two-edge scope. -/
theorem first_subset_both : first ⊆ both := by decide

/-- A scope allowing only the first replacement has two possible designations. -/
theorem subset_first {K : Finset (Edge Unit)} (h : K ⊆ first) :
    K = noneSet ∨ K = first := by
  by_cases hf : f ∈ K
  · exact .inr (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hf))
  · left
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
    exact hf ((Finset.mem_singleton.mp (h he)) ▸ he)

/-- The first path of length one. -/
def pathF : Path () () := Path.nil.cons false

/-- The second path of length one. -/
def pathG : Path () () := Path.nil.cons true

/-- A presentation with faces indexed by `B` and no higher constraints.
It is finite when `B` is finite, as in Examples 21.29 and 21.33. -/
abbrev diagram {B : Type} (l r : B → Path () ()) : Cells.{0,0,0,0} Unit where
  F := B
  src _ := ()
  tgt _ := ()
  left := l
  right := r
  G := Empty
  start h := h.elim
  finish h := h.elim
  initial h := h.elim
  final h := h.elim
  upper h := h.elim
  lower h := h.elim

variable (R : Type*) [CommRing R]

/-- Each path through translations has identity linear part. -/
theorem linear_identity {x y : Unit} (w : Path x y) :
    linearPart (fun _ : Edge Unit => LinearEquiv.refl R R) w = LinearEquiv.refl R R := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    apply LinearEquiv.ext
    intro a
    rw [linearPart_cons, ih]
    rfl

/-- Face alignment is automatic for these actual diagrams. -/
theorem identity_align (W : Cells Unit) (i : W.F) :
    linearPart (fun _ : Edge Unit => LinearEquiv.refl R R) (W.left i) =
      linearPart (fun _ : Edge Unit => LinearEquiv.refl R R) (W.right i) := by
  rw [linear_identity, linear_identity]

end SHIGURE.Ariadne.Overwrite
