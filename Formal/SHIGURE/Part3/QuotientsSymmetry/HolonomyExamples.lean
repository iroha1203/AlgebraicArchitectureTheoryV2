import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyLifts
import Mathlib.Data.ZMod.Basic

/-!
# Example 9.16: the two-vertex protocol with nonsplit change projection

The edge out of the first vertex acts identically and the returning edge exchanges the
two states. Both lifts of the visible vertex exchange square to the same nontrivial
vertical change.
-/

namespace SHIGURE.Holonomy
open CategoryTheory

namespace TwoCycle

/-- The graph in Example 9.16 has one named edge from each Boolean vertex to its opposite. The
source determines which of the two edges is traversed. -/
scoped instance quiver : Quiver Bool where Hom v w := PLift (w = !v)

/-- Example 9.16 prescribes no extra equations between parallel paths, so the only cancellations
come from the free groupoid. -/
def noLaw : Law Bool := fun {_ _} _ _ => False

/-- The nonidentity permutation of the two Boolean values. In Example 9.16 it acts on the returning
edge, and on vertices it represents the visible exchange. -/
def flip : Equiv.Perm Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- The protocol of Example 9.16 has two states in each fiber. The edge leaving the first vertex
acts identically and the edge returning from the second vertex flips the state. -/
def model : Model noLaw where
  fiber _ := Bool
  edge := fun {v _} _ => if v then flip else Equiv.refl Bool
  respects := by intro _ _ _ _ h; exact h.elim

/-- A permutation of two vertices preserves the opposite-vertex relation, so it acts on the two
directed edges of Example 9.16. -/
private theorem perm_neg (g : Equiv.Perm Bool) (x : Bool) : g (!x) = !(g x) := by
  have ne := g.injective.ne (by decide : false ≠ true)
  cases x <;> cases h₁ : g false <;> cases h₂ : g true <;> simp_all

/-- The visible permutations in Example 9.16 act on both named edges through their endpoints.
Exchanging the vertices exchanges the edges. -/
def visible : Visible noLaw (Equiv.Perm Bool) where
  vertexMap := MonoidHom.id _
  edgeMap := fun g {x y} e => ⟨by change g y = !(g x); rw [e.down, perm_neg]⟩
  edge_one := by
    intro x y e
    apply heq_of_eq
    exact @Subsingleton.elim (PLift (y = !x)) _ _ _
  edge_mul := by
    intro g h x y e
    apply heq_of_eq
    exact @Subsingleton.elim (PLift (g (h y) = !(g (h x)))) _ _ _
  faithful := by intro g h _; exact h
  preserves := by intro _ _ _ _ _ h; exact h.elim

/-- The Boolean flag records whether a permutation exchanges the two elements. -/
private def switch (b : Bool) : Equiv.Perm Bool := if b then flip else 1

/-- A permutation of two points is determined by its value at the first point. -/
private theorem perm_form (g : Equiv.Perm Bool) : g = switch (g false) := by
  ext x
  cases x
  · cases h : g false <;> rfl
  · have h := perm_neg g false
    change g true = !(g false) at h
    rw [h]
    cases g false <;> rfl

/-- The change of sign identifying the visible group with the additive residues modulo two. -/
private def visibleCoord : Multiplicative (ZMod 2) ≃* Equiv.Perm Bool where
  toFun n := switch (decide (n.toAdd = 1))
  invFun g := Multiplicative.ofAdd (if g false then 1 else 0)
  left_inv := by exact (by decide : ∀ n : ZMod 2,
    (if switch (decide (n = 1)) false then (1 : ZMod 2) else 0) = n)
  right_inv := by
    intro g
    trans switch (g false)
    · change switch (decide ((if g false then (1 : ZMod 2) else 0) = 1)) = _
      cases g false <;> rfl
    · exact (perm_form g).symm
  map_mul' := by
    intro a b
    ext x
    exact (by decide : ∀ (a b : ZMod 2) (x : Bool), switch (decide (a + b = 1)) x =
      switch (decide (a = 1)) (switch (decide (b = 1)) x)) a.toAdd b.toAdd x

/-- The edge out of the first vertex determines the lift at the second vertex. -/
private theorem lift_formula {g : Equiv.Perm Bool} (a : Lift model visible g) (v x : Bool) :
    a.atVertex v x = switch (xor (a.atVertex false false) (g false && v)) x := by
  have hf (z : Bool) := Equiv.congr_fun (perm_form (a.atVertex false)) z
  cases v
  · simpa using hf x
  · have h := Equiv.congr_fun (a.natural (⟨rfl⟩ : false ⟶ true)) x
    change a.atVertex true x = (if g false then flip else Equiv.refl Bool) (a.atVertex false x) at h
    rw [h, hf x]
    cases g false <;> cases a.atVertex false false <;> cases x <;> rfl

/-- The visible flag and the choice at the first vertex give both possible lifts. -/
private def tableLift (g d : Bool) : Lift model visible (switch g) where
  atVertex v := switch (xor d (g && v))
  natural := by
    intro v w e
    obtain rfl : w = !v := e.down
    ext x
    cases v <;> cases g <;> cases d <;> cases x <;> rfl

/-- Realize the four fiber tables as permutations of the actual total state. -/
private noncomputable def table (g d : Bool) : Change model visible :=
  (((lift_fiber_equivalence model visible (switch g)).choose) (tableLift g d)).val

/-- A table retains its visible permutation even before the state action is evaluated. -/
private theorem table_projection (g d : Bool) : projection model visible (table g d) = switch g :=
  (((lift_fiber_equivalence model visible (switch g)).choose) (tableLift g d)).property

/-- At the second vertex a visible exchange contributes the extra fiber flip. -/
private theorem table_apply (g d v x : Bool) :
    (table g d).val.2 ⟨v, x⟩ = ⟨switch g v, switch (xor d (g && v)) x⟩ :=
  (lift_fiber_equivalence model visible (switch g)).choose_spec (tableLift g d) v x

/-- Equality of the visible label and the state maps determines the pair in the change group. -/
private theorem change_ext {a b : Change model visible} (h : projection model visible a =
    projection model visible b) (k : ∀ v x : Bool, a.val.2 ⟨v, x⟩ = b.val.2 ⟨v, x⟩) : a = b := by
  apply Subtype.ext
  apply Prod.ext h
  apply Equiv.ext
  rintro ⟨v, x⟩
  exact k v x

/-- Every actual change is one of the four tables, by the edge equation for its lift. -/
private theorem table_exhaustive (a : Change model visible) : ∃ g d, a = table g d := by
  let g := projection model visible a
  obtain ⟨E, hE⟩ := lift_fiber_equivalence model visible g
  let b := E.symm ⟨a, rfl⟩
  refine ⟨g false, b.atVertex false false, change_ext ((perm_form g).trans (table_projection _ _).symm) ?_⟩
  intro v x
  have h := hE b v x
  rw [show E b = ⟨a, rfl⟩ from E.apply_symm_apply _] at h
  rw [h, table_apply, lift_formula]
  exact congrArg (fun y : Bool => (⟨y, _⟩ : State model)) (Equiv.congr_fun (perm_form g) v)

/-- Visible and base-fiber flags are the low and high bits of the residue. -/
private def low (n : ZMod 4) := decide (n.val % 2 = 1)
/-- The high bit records the flip of the fiber at the first vertex. -/
private def high (n : ZMod 4) := decide (2 ≤ n.val)

/-- Addition modulo four acts on the visible low bit by composition of flips. -/
private theorem low_add : ∀ (a b : ZMod 4) (v : Bool), switch (low (a + b)) v =
    switch (low a) (switch (low b) v) := by decide

/-- Binary addition carries from the vertex flag to the fiber flag. -/
private noncomputable def cycleCoord : Multiplicative (ZMod 4) ≃* Change model visible := by
  let F : Multiplicative (ZMod 4) →* Change model visible :=
    { toFun := fun n => table (low n.toAdd) (high n.toAdd)
      map_one' := by
        apply change_ext
        · exact (table_projection _ _).trans rfl
        · intro v x
          rw [table_apply]
          cases v <;> cases x <;> rfl
      map_mul' := by
        intro a b
        apply change_ext
        · rw [(projection model visible).map_mul, table_projection, table_projection, table_projection]
          ext v
          exact low_add a.toAdd b.toAdd v
        · intro v x
          change (table _ _).val.2 ⟨v, x⟩ = (table _ _).val.2 ((table _ _).val.2 ⟨v, x⟩)
          rw [table_apply, table_apply, table_apply]
          apply Sigma.ext
          · exact low_add a.toAdd b.toAdd v
          · apply heq_of_eq
            exact (by decide : ∀ (a b : ZMod 4) (v x : Bool),
              switch (xor (high (a+b)) (low (a+b) && v)) x =
                switch (xor (high a) (low a && switch (low b) v))
                  (switch (xor (high b) (low b && v)) x)) a.toAdd b.toAdd v x }
  apply MulEquiv.ofBijective F
  constructor
  · intro a b h
    have hs := congrArg (fun t : Change model visible => t.val.2 ⟨false, false⟩) h
    change (table _ _).val.2 _ = (table _ _).val.2 _ at hs
    rw [table_apply, table_apply] at hs
    exact (by decide : ∀ a b : ZMod 4, switch (low a) false = switch (low b) false →
      switch (xor (high a) (low a && false)) false = switch (xor (high b) (low b && false)) false →
      a = b) a.toAdd b.toAdd (congrArg Sigma.fst hs) (congrArg (fun s : State model => (s.2 : Bool)) hs)
  · intro a
    obtain ⟨g, d, rfl⟩ := table_exhaustive a
    obtain ⟨n, hg, hd⟩ := (by decide : ∀ g d : Bool, ∃ n : ZMod 4, low n = g ∧ high n = d) g d
    exact ⟨Multiplicative.ofAdd n, congrArg₂ table hg hd⟩

/-- Example 9.16 identifies the visible group with the residues modulo two by assigning residue one
to the vertex exchange. -/
theorem visible_cyclic : Nonempty (Equiv.Perm Bool ≃* Multiplicative (ZMod 2)) :=
  ⟨visibleCoord.symm⟩

/-- Read the change represented by a residue in the two-vertex lift table. -/
private theorem cycle_table (n : Multiplicative (ZMod 4)) :
    cycleCoord n = table (low n.toAdd) (high n.toAdd) := rfl

/-- The even residues act exactly by flipping both fibers together. -/
private noncomputable def verticalCoord : Multiplicative (ZMod 2) ≃* Vertical model visible := by
  let even (n : Multiplicative (ZMod 2)) : Multiplicative (ZMod 4) :=
    Multiplicative.ofAdd (if n.toAdd = 1 then 2 else 0)
  let E : Multiplicative (ZMod 2) →* Vertical model visible :=
    { toFun n := ⟨cycleCoord (even n), by
        change projection model visible _ = 1
        rw [cycle_table, table_projection]
        by_cases h : n.toAdd = 1 <;> simp only [even, h, if_true, if_false] <;> rfl⟩
      map_one' := Subtype.ext cycleCoord.map_one
      map_mul' := fun a b => Subtype.ext (by
        change cycleCoord (even (a*b)) = cycleCoord (even a) * cycleCoord (even b)
        rw [← map_mul]
        apply congrArg cycleCoord
        exact (by decide : ∀ a b : ZMod 2,
          (if a+b = 1 then (2 : ZMod 4) else 0) =
          (if a = 1 then 2 else 0) + (if b = 1 then 2 else 0)) a.toAdd b.toAdd) }
  apply MulEquiv.ofBijective E
  constructor
  · intro a b h
    have hh : cycleCoord (even a) = cycleCoord (even b) :=
      congrArg (fun k : Vertical model visible => k.val) h
    have h' := cycleCoord.injective hh
    exact (by decide : ∀ a b : ZMod 2, (if a = 1 then (2 : ZMod 4) else 0) =
      (if b = 1 then 2 else 0) → a = b) a.toAdd b.toAdd h'
  · intro k
    obtain ⟨g, d, h⟩ := table_exhaustive k.val
    have hk := k.property
    change projection model visible k.val = 1 at hk
    rw [h, table_projection] at hk
    cases g
    · cases d
      · exact ⟨1, Subtype.ext ((cycle_table _).trans h.symm)⟩
      · refine ⟨Multiplicative.ofAdd 1, Subtype.ext ((cycle_table _).trans ?_)⟩
        exact (congrArg₂ table (by decide : low (even (Multiplicative.ofAdd 1)).toAdd = false)
          (by decide : high (even (Multiplicative.ofAdd 1)).toAdd = true)).trans h.symm
    · exact False.elim (Bool.noConfusion (Equiv.congr_fun hk false))

/-- Example 9.16 classifies the two fibers of the change projection. A vertical lift acts by the
same permutation on both fibers, while a lift of the exchange flips exactly one. The vertical group
is cyclic of order two. -/
theorem kernel_and_swapping_lifts :
    (∀ a : Lift model visible 1,
      (a.atVertex false, a.atVertex true) = ((1, 1) : Equiv.Perm Bool × Equiv.Perm Bool) ∨
      (a.atVertex false, a.atVertex true) = (flip, flip)) ∧
    (∀ p : Equiv.Perm Bool × Equiv.Perm Bool,
      (∃ a : Lift model visible flip, (a.atVertex false, a.atVertex true) = p) ↔
       p = (1, flip) ∨ p = (flip, 1)) ∧
    Nonempty (Vertical model visible ≃* Multiplicative (ZMod 2)) := by
  refine ⟨?_, ?_, ⟨verticalCoord.symm⟩⟩
  · intro a
    have hf (v : Bool) : a.atVertex v = switch (a.atVertex false false) := by
      ext x
      simpa using lift_formula a v x
    rw [hf false, hf true]
    cases a.atVertex false false
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro p
    constructor
    · rintro ⟨a, rfl⟩
      have hf (v : Bool) : a.atVertex v = switch (xor (a.atVertex false false) v) := by
        ext x
        simpa [flip] using lift_formula a v x
      rw [hf false, hf true]
      cases a.atVertex false false
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨tableLift true false, rfl⟩
      · exact ⟨tableLift true true, rfl⟩

/-- In Example 9.16 either lift of the vertex exchange squares to the same nonidentity vertical
change, which flips both fibers. Both lifts have fourth power equal to the identity. -/
theorem swapping_squares :
    ∃ k : Vertical model visible, k ≠ 1 ∧
      (∀ v x : Bool, k.val.val.2 ⟨v, x⟩ = ⟨v, flip x⟩) ∧
      ∀ a : Change model visible, projection model visible a = flip →
        a ^ 2 = k.val ∧ a ^ 4 = 1 := by
  let k : Vertical model visible := ⟨table false true, table_projection false true⟩
  refine ⟨k, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun k : Vertical model visible => k.val.val.2 ⟨false, false⟩) h
    change (table false true).val.2 ⟨false, false⟩ = ⟨false, false⟩ at he
    rw [table_apply] at he
    exact Bool.noConfusion (congrArg (fun s : State model => (s.2 : Bool)) he)
  · intro v x
    rw [show k.val = table false true from rfl, table_apply]
    cases v <;> cases x <;> rfl
  · intro a ha
    obtain ⟨n, rfl⟩ := cycleCoord.surjective a
    rw [cycle_table, table_projection] at ha
    have odd : low n.toAdd = true := by
      have hv := Equiv.congr_fun ha false
      cases h : low n.toAdd <;> simp [h, switch, flip] at hv ⊢
    have hk : k.val = cycleCoord (Multiplicative.ofAdd 2) := by
      rw [cycle_table]
      exact congrArg₂ table (by decide : false = low 2) (by decide : true = high 2)
    rw [← map_pow, ← map_pow, hk, ← cycleCoord.map_one]
    exact ⟨congrArg cycleCoord ((by decide : ∀ n : ZMod 4, low n = true →
      (Multiplicative.ofAdd n) ^ 2 = Multiplicative.ofAdd 2) n.toAdd odd),
      congrArg cycleCoord ((by decide : ∀ n : ZMod 4, (Multiplicative.ofAdd n) ^ 4 = 1) n.toAdd)⟩

/-- Example 9.16 identifies all actual changes of the protocol with the cyclic group of order four
via the visible and fiber actions. -/
theorem change_cyclic : Nonempty (Change model visible ≃* Multiplicative (ZMod 4)) := ⟨cycleCoord.symm⟩

/-- Example 9.16 identifies the actual projection with reduction modulo two in cyclic coordinates.
The low bit records whether a change exchanges the vertices. -/
theorem projection_mod_two :
    ∃ (E : Change model visible ≃* Multiplicative (ZMod 4))
      (H : Equiv.Perm Bool ≃* Multiplicative (ZMod 2)),
      ∀ a, (H (projection model visible a)).toAdd = ((E a).toAdd.val : ZMod 2) := by
  refine ⟨cycleCoord.symm, visibleCoord.symm, ?_⟩
  intro a
  obtain ⟨n, rfl⟩ := cycleCoord.surjective a
  rw [MulEquiv.symm_apply_apply, cycle_table, table_projection]
  exact (by decide : ∀ n : ZMod 4, (if switch (low n) false then (1 : ZMod 2) else 0) =
    (n.val : ZMod 2)) n.toAdd

/-- Every visible element in Example 9.16 has a lift. A group section would send the exchange to an
element whose square is the identity, whereas each of its lifts squares to the nonidentity vertical
change. -/
theorem all_lift_but_no_section :
    Function.Surjective (projection model visible) ∧
    ¬ ∃ s : Equiv.Perm Bool →* Change model visible, Function.RightInverse s (projection model visible) := by
  constructor
  · intro g
    exact ⟨table (g false) false, (table_projection _ _).trans (perm_form g).symm⟩
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk, _, h⟩ := swapping_squares
    have square := (h (s flip) (hs flip)).1
    have hf : flip ^ 2 = (1 : Equiv.Perm Bool) := by ext x; cases x <;> rfl
    rw [← map_pow, hf, map_one] at square
    exact hk (Subtype.ext square.symm)

end TwoCycle

end SHIGURE.Holonomy
