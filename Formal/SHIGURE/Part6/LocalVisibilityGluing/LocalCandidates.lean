import Formal.SHIGURE.Part6.LocalVisibilityGluing.SharedValues
import Mathlib.Tactic.Simps.Basic

/-! # Primitive conditions and local candidates

Construction 20.21 on a dependent family of coordinate domains.

## Implementation notes

We index the conditions by the patch to which they are assigned. For a
single index type and an assignment function these indices are its fibers.
The support and test remain independent of the cover. This makes support
containment an explicit input to local restriction and keeps the global
condition independent of it. The constructions work for arbitrary index
types, in particular for the finite covers in the chapter.
-/

namespace SHIGURE.LocalVisibility

universe v d i a z l
variable {V : Type v} {I : Type i} {D : V → Type d} {A : I → Type a}

/-- Construction 20.21. On patch `i`, each primitive condition reads only
its own support, with the original dependent coordinate types. -/
@[ext]
structure Rules (D : V → Type d) (A : I → Type a) where
  /-- Coordinates involved in the assigned condition. -/
  support : ∀ i, A i → Set V
  /-- Allowed values on that support. -/
  test : ∀ i a, ((v : support i a) → D v) → Prop

/-- The patch pairs used for (20.7), with neither diagonals nor reversed duplicates. -/
abbrev Pair (I : Type i) [LT I] := {p : I × I // p.1 < p.2}

/-- Construction 20.21. The actual shared space is the dependent product
of the original domains over the overlap. -/
abbrev Overlap (D : V → Type d) [LT I] (patch : I → Set V) (p : Pair I) :=
  (v : ↥(patch p.val.1 ∩ patch p.val.2)) → D v

/-- The inverse image defining the local solutions in Construction 20.21. -/
def lawful {X : I → Type d} {Z : I → Type z} (e : ∀ i, X i → Z i)
    (ok : ∀ i, Set (Z i)) (i : I) : Set (X i) :=
  e i ⁻¹' ok i

/-- Membership API for the local Law preimage. -/
theorem mem_lawful {X : I → Type d} {Z : I → Type z} (e : ∀ i, X i → Z i)
    (ok : ∀ i, Set (Z i)) (i : I) (x : X i) :
    x ∈ lawful e ok i ↔ e i x ∈ ok i := Iff.rfl

namespace Rules

variable (H : Rules D A)

/-- Global admissibility is checked directly on the support of every
primitive condition, before any cover or local candidates are used. -/
def omega : Set ((v : V) → D v) :=
  {x | ∀ i a, H.test i a ((H.support i a).restrict x)}

/-- API for the global candidate set of Construction 20.21. -/
theorem mem_omega (x : ∀ v, D v) :
    x ∈ H.omega ↔ ∀ i a, H.test i a ((H.support i a).restrict x) := Iff.rfl

/-- Reindex a list of primitive conditions by their designated patches. -/
@[simps]
def assign {B : Type a} (owner : B → I) (s : B → Set V)
    (test : ∀ b, ((v : s b) → D v) → Prop) : Rules D (fun i => {b // owner b = i}) where
  support _ b := s b.val
  test _ b := test b.val

/-- Reindexing does not change the set of globally allowed objects. -/
theorem mem_assign_omega {B : Type a} (owner : B → I) (s : B → Set V)
    (test : ∀ b, ((v : s b) → D v) → Prop) (x : ∀ v, D v) :
    x ∈ (assign owner s test).omega ↔ ∀ b, test b ((s b).restrict x) :=
  ⟨fun h b => h (owner b) ⟨b, rfl⟩, fun h _ b => h b.val⟩

variable (patch : I → Set V) (inside : ∀ i a, H.support i a ⊆ patch i)

/-- The local set `Xᵢ` of Construction 20.21 checks just the assigned
primitive conditions, including any prescribed fixed values. -/
def candidates (i : I) : Set ((v : patch i) → D v) :=
  {x | ∀ a, H.test i a (Set.restrict₂ (inside i a) x)}

/-- API for a candidate on one patch. -/
theorem mem_candidates (i : I) (x : (v : patch i) → D v) :
    x ∈ H.candidates patch inside i ↔
      ∀ a, H.test i a (Set.restrict₂ (inside i a) x) := Iff.rfl

/-- The support assumption in Construction 20.21 lets the same tests
be performed on restrictions of a global assignment. -/
theorem omega_iff_restrict (x : ∀ v, D v) :
    x ∈ H.omega ↔ ∀ i, (patch i).restrict x ∈ H.candidates patch inside i :=
  Iff.rfl

/-- Restrict a global candidate to any patch. -/
def restrict (x : H.omega) (i : I) : H.candidates patch inside i :=
  ⟨(patch i).restrict x.val, (H.omega_iff_restrict patch inside x.val).mp x.property i⟩

/-- Reading a restricted candidate gives exactly the original coordinate. -/
theorem restrict_apply (x : H.omega) (i : I) (v : patch i) :
    (H.restrict patch inside x i).val v = x.val v := rfl

/-- Construction 20.21. Evaluate each assigned Law on its support inside
the patch. The entire tuple of evaluations can serve as `eᵢ`. -/
def evaluate {L : I → Type l} (s : ∀ i, L i → Set V) (hs : ∀ i j, s i j ⊆ patch i)
    {Z : (i : I) → L i → Type z} (e : ∀ i j, ((v : s i j) → D v) → Z i j)
    (i : I) (x : H.candidates patch inside i) (j : L i) : Z i j :=
  e i j (Set.restrict₂ (hs i j) x.val)

/-- Evaluation after restriction to an assigned patch computes the original
Law on its designated support. -/
theorem evaluate_restrict {L : I → Type l} (s : ∀ i, L i → Set V)
    (hs : ∀ i j, s i j ⊆ patch i) {Z : (i : I) → L i → Type z}
    (e : ∀ i j, ((v : s i j) → D v) → Z i j) (x : H.omega) (i : I) (j : L i) :
    H.evaluate patch inside s hs e i (H.restrict patch inside x i) j =
      e i j ((s i j).restrict x.val) := rfl

/-- The global solution set in Construction 20.21. Taking `F = lawful e ok`
tests all the assigned Laws. -/
def solutions (F : ∀ i, Set (H.candidates patch inside i)) : Set H.omega :=
  {x | ∀ i, H.restrict patch inside x i ∈ F i}

/-- Construction 20.21 in terms of evaluations and acceptable values. -/
theorem mem_solutions_lawful {Z : I → Type z}
    (e : ∀ i, H.candidates patch inside i → Z i) (ok : ∀ i, Set (Z i)) (x : H.omega) :
    x ∈ H.solutions patch inside (lawful e ok) ↔
      ∀ i, e i (H.restrict patch inside x i) ∈ ok i := Iff.rfl

/-- The two actual coordinate restrictions used in (20.7). -/
@[simps]
def shared [LT I] :
    Shared (fun i => H.candidates patch inside i) (Overlap D patch) where
  left p := p.val.1
  right p := p.val.2
  first _ x := Set.restrict₂ Set.inter_subset_left x.val
  second _ x := Set.restrict₂ Set.inter_subset_right x.val

end Rules
end SHIGURE.LocalVisibility
