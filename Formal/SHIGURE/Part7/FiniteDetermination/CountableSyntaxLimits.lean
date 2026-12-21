import Formal.SHIGURE.Part7.FiniteDetermination.GraphFiniteDetermination
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.List

/-! # The two-point protocol and countable syntax (Proposition 23.6)

## Implementation notes

The automorphism group starts as a subgroup of all permutations of the
total state space. With no operation names its observation equation is the
only restriction. We identify its elements with the native changes from
Theorem 23.1 and check multiplication at the level of whole permutations.
The coordinates on the product of two-element groups are computed by
evaluating at false. The diagonal construction differs from the n-th interpretation on the
n-th coordinate for every n.

`Presentation` keeps arrow expressions indexed by both endpoints. Forgetting
the endpoints would lose the distinction between expressions in different
hom sets. Assuming countability of the combined syntax up front would skip
the passage from the separate hypotheses of Proposition 23.6 to the
countability of the dependent sum.
-/

universe u v

namespace SHIGURE.FiniteDetermination.TwoPoint

open CategoryTheory

/-- There is no directed operation between any two visible vertices of X_*. -/
def graph : Quiver ℕ := ⟨fun _ _ => Empty⟩

attribute [local instance] graph

/-- Each natural number carries its own two internal states. -/
abbrev State := ℕ × Bool

/-- The observation of X_* records only the vertex. -/
def observe : State → ℕ := Prod.fst

/-- Proposition 23.6, the full observation-preserving subgroup. -/
def vertexFixed : Subgroup (Equiv.Perm State) where
  carrier := {p | ∀ s, observe (p s) = observe s}
  one_mem' := fun _ => rfl
  mul_mem' := fun {_ q} hp hq s => (hp (q s)).trans (hq s)
  inv_mem' := fun {p} hp s => (hp (p.symm s)).symm.trans (congrArg observe (p.apply_symm_apply s))

/-- The group of automorphisms over the visible identity. -/
abbrev AutVert := ↥vertexFixed

/-- Internal exchange at every vertex is a genuine nonidentity element. -/
theorem internal_swap :
    ∃ p : AutVert, p.val (0, false) = (0, true) ∧ p ≠ 1 := by
  let p : AutVert := ⟨(Equiv.refl ℕ).prodCongr (Equiv.swap false true), fun _ => rfl⟩
  have swap : p.val (0, false) = (0, true) := by decide
  refine ⟨p, swap, fun hp => ?_⟩
  rw [hp] at swap
  exact Bool.false_ne_true (congrArg Prod.snd swap)

/-- A permutation exchanging visible vertices is excluded by the observation equation. -/
theorem visible_swap :
    (Equiv.swap 0 1).prodCongr (Equiv.refl Bool) ∉ vertexFixed := by
  intro h
  have bad := h (0, false)
  exact Nat.one_ne_zero bad

/-- All changes of Theorem 23.1 for X_* over the identity. -/
abbrev ProtocolChange := Graph.Change (Graph.VisibleAut.refl ℕ) Bool

/-- There are no further generator constraints. This correspondence preserves
the original state permutation in both directions. -/
def changeEquiv : AutVert ≃ ProtocolChange where
  toFun p := ⟨p.val, fun n b => p.property (n, b), fun {_ _} e => nomatch e⟩
  invFun h := ⟨h.state, fun s => h.covers s.1 s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On the actual state space the inverse correspondence keeps the given action. -/
theorem changeEquiv_symm_val (h : ProtocolChange) : (changeEquiv.symm h).val = h.state := rfl

/-- Proposition 23.6, the first group isomorphism, retaining each fiber permutation. -/
def productEquiv : AutVert ≃* (ℕ → Equiv.Perm Bool) where
  toEquiv := changeEquiv.trans (Graph.edgelessEquiv (Graph.VisibleAut.refl ℕ) Bool
    (fun _ _ => ⟨fun e => nomatch e⟩))
  map_mul' p q := by
    funext n
    apply Equiv.ext
    intro b
    change (p.val (q.val (n, b))).2 = (p.val (n, (q.val (n, b)).2)).2
    have eq : (q.val (n, b)).1 = n := q.property (n, b)
    exact congrArg (fun s => (p.val s).2) (Prod.ext eq rfl)

/-- Each product coordinate acts on the original observed fiber. -/
theorem productEquiv_apply (p : AutVert) (n : ℕ) (b : Bool) :
    p.val (n, b) = (n, productEquiv p n b) :=
  Prod.ext (p.property (n, b)) rfl

/-- Interpret false as zero and true as one in the field of two elements. -/
def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv := by decide
  right_inv := by decide

/-- A permutation of the two states acts by translation by its value at zero. -/
theorem bit_action (p : Equiv.Perm Bool) (b : Bool) :
    bit (p b) = bit b + bit (p false) := by
  have ne : p true ≠ p false := p.injective.ne Bool.false_ne_true.symm
  cases b
  · exact (zero_add _).symm
  · revert ne
    generalize p true = x
    generalize p false = y
    cases x <;> cases y <;> decide

/-- Classify the two permutations by their offsets. -/
def offset : Equiv.Perm Bool ≃ ZMod 2 where
  toFun p := bit (p false)
  invFun x := (bit.trans (Equiv.addRight x)).trans bit.symm
  left_inv p := by
    apply Equiv.ext
    intro b
    apply bit.injective
    change bit (bit.symm (bit b + bit (p false))) = bit (p b)
    rw [bit.apply_symm_apply, bit_action p b]
  right_inv x := by
    change bit (bit.symm (0 + x)) = x
    rw [bit.apply_symm_apply, zero_add]

/-- Composition corresponds to addition of offsets in the field of two elements. -/
theorem offset_mul (p q : Equiv.Perm Bool) : offset (p * q) = offset p + offset q :=
  (bit_action p (q false)).trans (add_comm _ _)

/-- Proposition 23.6, the second group isomorphism. The right hand side uses
pointwise addition, written multiplicatively to match permutation composition. -/
def offsetsEquiv : (ℕ → Equiv.Perm Bool) ≃* Multiplicative (ℕ → ZMod 2) where
  toEquiv := (Equiv.piCongrRight (fun _ : ℕ => offset)).trans Multiplicative.ofAdd
  map_mul' p q := congrArg Multiplicative.ofAdd (funext fun n => offset_mul (p n) (q n))

/-- Every vertex-fixing automorphism is uniquely given by a binary sequence. -/
def coordinates : AutVert ≃* Multiplicative (ℕ → ZMod 2) :=
  productEquiv.trans offsetsEquiv

/-- Reading at zero gives the group coordinate itself. -/
theorem coordinates_apply (p : AutVert) (n : ℕ) :
    (coordinates p).toAdd n = bit (p.val (n, false)).2 := rfl

/-- The original action is addition of the corresponding coordinate. -/
theorem action (p : AutVert) (n : ℕ) (b : Bool) :
    bit (p.val (n, b)).2 = bit b + (coordinates p).toAdd n :=
  bit_action (productEquiv p n) b

/-- Evaluate the characteristic function of the chosen set at n. -/
noncomputable def member (A : Set ℕ) (n : ℕ) : Bool := by
  classical
  exact decide (n ∈ A)

/-- Membership is recovered from the characteristic function. -/
theorem member_iff (A : Set ℕ) (n : ℕ) : member A n = true ↔ n ∈ A := by
  classical
  exact decide_eq_true_iff

/-- The automorphism σ_A exchanges the two states at each selected vertex. -/
noncomputable def flips (A : Set ℕ) : AutVert :=
  coordinates.symm (Multiplicative.ofAdd fun n => bit (member A n))

/-- Its translation coordinate is exactly the characteristic function. -/
theorem flips_coordinate (A : Set ℕ) (n : ℕ) :
    (coordinates (flips A)).toAdd n = bit (member A n) := by
  unfold flips
  rw [coordinates.apply_symm_apply]
  rfl

/-- Proposition 23.6, the formula on each state, with addition in the field of two elements. -/
theorem flips_action (A : Set ℕ) (n : ℕ) (b : Bool) :
    bit ((flips A).val (n, b)).2 = bit b + bit (member A n) :=
  (action (flips A) n b).trans (congrArg (bit b + ·) (flips_coordinate A n))

/-- The actual output pair on a selected vertex. -/
theorem flips_of_mem (A : Set ℕ) (n : ℕ) (h : n ∈ A) (b : Bool) :
    (flips A).val (n, b) = (n, !b) := by
  refine Prod.ext ((flips A).property _) (bit.injective ?_)
  change bit ((flips A).val (n, b)).2 = bit (!b)
  rw [flips_action, (member_iff A n).mpr h]
  cases b <;> decide

/-- The actual output pair on every other vertex. -/
theorem flips_of_notMem (A : Set ℕ) (n : ℕ) (h : n ∉ A) (b : Bool) :
    (flips A).val (n, b) = (n, b) := by
  refine Prod.ext ((flips A).property _) (bit.injective ?_)
  change bit ((flips A).val (n, b)).2 = bit b
  have h0 : member A n = false := Bool.eq_false_of_not_eq_true (mt (member_iff A n).mp h)
  rw [flips_action, h0]
  exact add_zero _

/-- Every subset gives a self-inverse automorphism. -/
theorem flips_inv (A : Set ℕ) : (flips A)⁻¹ = flips A := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨n, b⟩
  change (flips A).val ((flips A).val (n, b)) = (n, b)
  by_cases h : n ∈ A
  · rw [flips_of_mem A n h, flips_of_mem A n h, Bool.not_not]
  · rw [flips_of_notMem A n h, flips_of_notMem A n h]

/-- Read the set of swapped vertices by evaluating each state with internal value zero. -/
def support (p : AutVert) : Set ℕ := {n | (p.val (n, false)).2 = true}

/-- Evaluation at zero recovers the original subset. -/
theorem support_flips (A : Set ℕ) : support (flips A) = A := by
  ext n
  change ((flips A).val (n, false)).2 = true ↔ _
  by_cases h : n ∈ A
  · rw [flips_of_mem A n h]
    exact iff_of_true rfl h
  · rw [flips_of_notMem A n h]
    exact iff_of_false Bool.false_ne_true h

/-- Reconstruct the given state permutation from the subset read at zero. -/
theorem flips_support (p : AutVert) : flips (support p) = p := by
  apply coordinates.injective
  apply Multiplicative.toAdd.injective
  funext n
  rw [flips_coordinate, coordinates_apply]
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  exact member_iff _ _

/-- The two directions in the subset description are inverse. -/
noncomputable def subsets : Set ℕ ≃ AutVert where
  toFun := flips
  invFun := support
  left_inv := support_flips
  right_inv := flips_support

/-- Every vertex-fixing automorphism has the displayed form in exactly one way. -/
theorem existsUnique_flips (p : AutVert) : ∃! A, flips A = p :=
  ⟨support p, flips_support p, fun A h => (support_flips A).symm.trans (congrArg support h)⟩

/-- The diagonal subset used against any sequence of interpretations. -/
def diagonal (d : ℕ → AutVert) : Set ℕ := {n | n ∉ support (d n)}

/-- The omitted automorphism differs from the n-th interpretation already on state (n,0). -/
theorem diagonal_differs (d : ℕ → AutVert) (n : ℕ) :
    (flips (diagonal d)).val (n, false) ≠ (d n).val (n, false) := by
  intro eq
  have agree : n ∈ support (flips (diagonal d)) ↔ n ∈ support (d n) := by
    unfold support
    simp only [Set.mem_setOf_eq, eq]
  rw [support_flips] at agree
  exact not_iff_self agree

/-- The identity is omitted by any interpretation of the empty syntax. -/
theorem empty_not_surjective {D : Sort u} [IsEmpty D] (decode : D → AutVert) :
    ¬ Function.Surjective decode := by
  intro h
  obtain ⟨d, _⟩ := h 1
  exact isEmptyElim d

/-- Proposition 23.6, an explicit omitted automorphism for every countable domain. -/
theorem omitted {D : Sort u} [Countable D] (decode : D → AutVert) :
    ∃ p : AutVert, ∀ d, decode d ≠ p := by
  cases isEmpty_or_nonempty D with
  | inl h => exact ⟨1, fun d => h.elim d⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat D
    refine ⟨flips (diagonal (decode ∘ e)), fun d hd => ?_⟩
    obtain ⟨n, rfl⟩ := he d
    exact diagonal_differs (decode ∘ e) n (congrArg (fun p : AutVert => p.val (n, false)) hd.symm)

/-- Proposition 23.6, no countable syntax is surjective, allowing an empty domain. -/
theorem countable_not_surjective {D : Sort u} [Countable D] (decode : D → AutVert) :
    ¬ Function.Surjective decode := by
  obtain ⟨p, hp⟩ := omitted decode
  rintro surj
  obtain ⟨d, eq⟩ := surj p
  exact hp d eq

/-- The automorphism group is uncountable. -/
theorem uncountable : Uncountable AutVert :=
  not_countable_iff.mp fun _ => countable_not_surjective (id : AutVert → AutVert)
    Function.surjective_id

/-- The finite-word specialization over any countable alphabet. -/
theorem words_not_surjective {Alphabet : Type u} [Countable Alphabet]
    (decode : List Alphabet → AutVert) : ¬ Function.Surjective decode :=
  countable_not_surjective decode

/-- The unique object of the groupoid with vertex-fixing changes as arrows. -/
abbrev star : SingleObj AutVert := SingleObj.star AutVert

/-- Composing interpretations in this groupoid composes their actual state maps. -/
theorem comp_apply (p q : star ⟶ star) (s : State) :
    ((p ≫ q : AutVert).val s) = (q : AutVert).val ((p : AutVert).val s) := rfl

/-- Object names and endpoint-indexed morphism expressions as in Proposition 23.6.
Only countability is required, with no algorithm for enumerating the syntax. -/
structure Presentation where
  /-- The type of names for the single object. -/
  names : Type u
  /-- An expression carries its source and target names. -/
  arrows : names → names → Type v
  /-- The object names form a countable set. -/
  names_countable : Countable names
  /-- Countability is imposed separately for each pair. -/
  arrows_countable : ∀ i j, Countable (arrows i j)

namespace Presentation

variable (S : Presentation.{u, v})

/-- The dependent sum retains both endpoints of every arrow expression. -/
abbrev Morphisms := Σ ij : S.names × S.names, S.arrows ij.1 ij.2

/-- Combined syntax for the unique object and the whole family of morphism expressions. -/
abbrev Combined := S.names ⊕ S.Morphisms

/-- The countable dependent sum of morphism expressions is countable. -/
theorem morphisms_countable : Countable S.Morphisms := by
  letI := S.names_countable
  letI := S.arrows_countable
  unfold Morphisms
  infer_instance

/-- The combined syntax remains countable. -/
theorem combined_countable : Countable S.Combined := by
  letI := S.names_countable
  letI := S.morphisms_countable
  unfold Combined
  infer_instance

/-- Even using all possible names cannot cover the single automorphism group. -/
theorem combined_not_surjective (decode : S.Combined → AutVert) :
    ¬ Function.Surjective decode :=
  letI := S.combined_countable
  countable_not_surjective decode

/-- A type-preserving interpretation sends object names to X_* and arrow expressions
to actual arrows of the one-object groupoid. -/
def interpret (map : ∀ i j, S.arrows i j → (star ⟶ star)) :
    S.Combined → SingleObj AutVert ⊕ AutVert
  | .inl _ => .inl star
  | .inr ⟨⟨i, j⟩, m⟩ => .inr (map i j m)

/-- An omitted arrow remains omitted after the object names are included. -/
theorem missing_arrow (map : ∀ i j, S.arrows i j → (star ⟶ star)) :
    ∃ p : AutVert, ∀ t, S.interpret map t ≠ Sum.inr p := by
  letI := S.morphisms_countable
  obtain ⟨p, hp⟩ := omitted (fun t : S.Morphisms => (map t.1.1 t.1.2 t.2 : AutVert))
  refine ⟨p, ?_⟩
  rintro (i | ⟨⟨i, j⟩, m⟩) h
  · cases h
  · exact hp ⟨(i, j), m⟩ (Sum.inr.inj h)

/-- Proposition 23.6 for all typed interpretations, including empty object or arrow syntax. -/
theorem typed_not_surjective (map : ∀ i j, S.arrows i j → (star ⟶ star)) :
    ¬ Function.Surjective (S.interpret map) := by
  obtain ⟨p, hp⟩ := S.missing_arrow map
  intro h
  obtain ⟨t, eq⟩ := h (Sum.inr p)
  exact hp t eq

/-- Even dropping the typing requirement cannot enlarge a countable image enough. -/
theorem sum_not_surjective (decode : S.Combined → SingleObj AutVert ⊕ AutVert) :
    ¬ Function.Surjective decode := by
  intro h
  apply S.combined_not_surjective (fun t => (decode t).elim (fun _ => 1) id)
  intro p
  obtain ⟨t, eq⟩ := h (Sum.inr p)
  exact ⟨t, congrArg (Sum.elim (fun _ : SingleObj AutVert => (1 : AutVert)) id) eq⟩

end Presentation

end SHIGURE.FiniteDetermination.TwoPoint
