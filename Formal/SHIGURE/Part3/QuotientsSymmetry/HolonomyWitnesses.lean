import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyExamples

/-!
# Concrete tests of the holonomy lifting conditions

Example 9.16 is connected to the root-loop and centralizer APIs using root zero and
its specified tree edge. An isolated two-vertex model supplies an impossible lift:
the visible exchange would identify an empty fiber with a singleton. The additional
observation reads the full Boolean fiber, distinguishing the two vertical changes.

## Implementation notes

The negative fixture uses unequal fibers and no edges so that the obstruction is a
literal failure of bijectivity, independently of the root equations. The root-equivalence
API then transports this impossibility to the equations classified by Theorem 9.12.
-/

namespace SHIGURE.Holonomy
open CategoryTheory

namespace UnequalFibers

/-- An edgeless graph tests Definition 9.10 on disconnected and empty fibers. -/
scoped instance quiver : Quiver Bool where Hom _ _ := Empty

/-- The edgeless negative fixture has no additional path equations. -/
def noLaw : Law Bool := fun {_ _} _ _ => False

/-- One component has no states and the other has a singleton, so exchanging them cannot lift. -/
def model : Model noLaw where
  fiber b := if b then Unit else Empty
  edge e := e.elim
  respects := by intro _ _ _ _ h; exact h.elim

/-- All vertex permutations are visible symmetries of the edgeless graph. -/
def visible : Visible noLaw (Equiv.Perm Bool) where
  vertexMap := MonoidHom.id _
  edgeMap := fun _ {_ _} e => e.elim
  edge_one := by intro _ _ e; exact e.elim
  edge_mul := by intro _ _ _ _ e; exact e.elim
  faithful := by intro _ h _; exact h
  preserves := by intro _ _ _ _ _ h; exact h.elim

/-- Each isolated vertex is its own normalized root in Definition 9.10. -/
def roots : Roots noLaw Bool where
  component := id
  root := id
  root_mem _ := rfl
  edge_mem e := e.elim
  path j v h := by cases h; exact 𝟙 _
  normalized _ := rfl

/-- The identity change is a positive instance of the total-state preservation condition. -/
theorem identity_preserves : Preserves model visible 1 1 :=
  (changeSubgroup model visible).one_mem

/-- In the edgeless fixture the identity admits both a lift and a solution of the root equations. -/
theorem identity_lift_and_root_solution :
    Nonempty (Lift model visible 1) ∧ Nonempty (RootData model visible roots 1) := by
  have ha := (liftable_iff model visible 1).mp (Liftable model visible).one_mem
  exact ⟨ha, ha.map (rootEquiv model visible roots 1)⟩

/-- A lift of the visible exchange would give an element of the empty fiber from the singleton. -/
theorem exchange_has_no_lift : ¬ Nonempty (Lift model visible TwoCycle.flip) := by
  rintro ⟨a⟩
  exact Empty.elim ((a.atVertex false).symm ())

/-- Proposition 9.14 detects the concrete nonliftable visible exchange. -/
theorem exchange_not_liftable : TwoCycle.flip ∉ Liftable model visible := by
  intro h
  exact exchange_has_no_lift ((liftable_iff model visible _).mp h)

/-- The actual root-equivalence of Theorem 9.12 rules out solutions of (9.9) for this exchange. -/
theorem exchange_has_no_root_solution :
    ¬ Nonempty (RootData model visible roots TwoCycle.flip) := by
  intro h
  exact exchange_has_no_lift (h.map (rootEquiv model visible roots TwoCycle.flip).symm)

end UnequalFibers

namespace TwoCycle

/-- In Example 9.16 the edge from false to true supplies the chosen path from the root to the other
vertex. -/
def treeEdge : false ⟶ true := ⟨rfl⟩

/-- In Example 9.16 the edge back to false completes the loop whose transport swaps the two fiber
elements. -/
def returnEdge : true ⟶ false := ⟨rfl⟩

/-- Root zero and the tree consisting of e give the normalized choices used in Example 9.16. -/
def roots : Roots noLaw Unit where
  component _ := ()
  root _ := false
  root_mem _ := rfl
  edge_mem _ := rfl
  path _ v _ := by
    cases v
    · exact 𝟙 _
    · exact namedEdge noLaw treeEdge
  normalized _ := rfl

/-- At root zero, the tree edge contributes the identity root-loop transport in (9.8). -/
theorem tree_root_loop_transport :
    model.transport (rootLoop roots () treeEdge rfl) = 1 := by
  change model.transport (𝟙 (vertex noLaw false) ≫ namedEdge noLaw treeEdge ≫
    Groupoid.inv (namedEdge noLaw treeEdge)) = 1
  rw [Category.id_comp, Groupoid.comp_inv]
  exact model.transport_id false

/-- The composite loop e then f in Example 9.16 has the nonidentity holonomy κ. -/
theorem cycle_transport :
    model.transport (namedEdge noLaw treeEdge ≫ namedEdge noLaw returnEdge) = flip := by
  rw [Model.transport_comp, Model.transport_namedEdge, Model.transport_namedEdge]
  ext x
  cases x <;> rfl

/-- At root zero with tree edge e, the f-loop is the return path e then f, whose action is κ. -/
theorem return_root_loop_transport :
    model.transport (rootLoop roots () returnEdge rfl) = flip := by
  change model.transport (namedEdge noLaw treeEdge ≫ namedEdge noLaw returnEdge ≫
    Groupoid.inv (𝟙 (vertex noLaw false))) = flip
  have hid : Groupoid.inv (𝟙 (vertex noLaw false)) = 𝟙 _ := by
    simpa only [Category.comp_id] using Groupoid.inv_comp (𝟙 (vertex noLaw false))
  rw [hid, Category.comp_id]
  exact cycle_transport

/-- A permutation of a two-element fiber is either the identity or κ, as used in Example 9.16. -/
private theorem perm_cases (g : Equiv.Perm Bool) : g = 1 ∨ g = flip := by
  have hn := g.injective.ne (by decide : false ≠ true)
  cases h₀ : g false <;> cases h₁ : g true
  · exact False.elim (hn (h₀.trans h₁.symm))
  · left; ext x; cases x <;> assumption
  · right; ext x; cases x <;> assumption
  · exact False.elim (hn (h₀.trans h₁.symm))

/-- The actual path holonomy in Example 9.16 is the full two-point permutation group. -/
theorem holonomy_eq_top : holonomy model false = ⊤ := by
  apply top_unique
  intro g _
  rcases perm_cases g with rfl | rfl
  · exact (holonomy model false).one_mem
  · exact ⟨rootLoop roots () returnEdge rfl, return_root_loop_transport⟩

/-- The centralizer of the actual path holonomy consists precisely of the two fiber permutations. -/
theorem holonomy_centralizer_eq_top :
    Subgroup.centralizer (holonomy model false).carrier = ⊤ := by
  apply top_unique
  intro g _ h _
  rcases perm_cases g with rfl | rfl <;> rcases perm_cases h with rfl | rfl <;> simp

/-- The centralizer group for root zero is C₂ via the general vertical-centralizer isomorphism
and the explicit kernel classification of Example 9.16. -/
theorem root_centralizers_cyclic :
    Nonempty (Centralizers model roots ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨E, _⟩ := vertical_centralizers model visible roots
  obtain ⟨K⟩ := kernel_and_swapping_lifts.2.2
  exact ⟨E.symm.trans K⟩

/-- The identity state permutation fails the vertex observation required to cover the exchange. -/
theorem exchange_identity_not_preserves : ¬ Preserves model visible flip 1 := by
  intro h
  have hf := h.1 ⟨false, false⟩
  exact Bool.noConfusion hf

/-- The identity is a positive instance of the total-state preservation condition in Example 9.16. -/
theorem identity_preserves : Preserves model visible 1 1 :=
  (changeSubgroup model visible).one_mem

/-- Reading the full fiber state defines an additional observation after Corollary 9.13. -/
def fullObservation : Observation model model where
  read _ := id
  natural _ _ := rfl

/-- The identity vertical change preserves the full-state additional observation. -/
theorem identity_preserves_full_observation :
    ∀ v z, ∃ z' : model.fiber v,
      (1 : Vertical model visible).val.val.2 ⟨v, z⟩ = ⟨v, z'⟩ ∧
        fullObservation.read v z' = fullObservation.read v z := by
  intro v z
  exact ⟨z, rfl, rfl⟩

/-- The nontrivial actual vertical change fails to preserve the full-state additional observation,
so the readout condition in Corollary 9.13 is a genuine restriction. -/
theorem vertical_flip_not_preserves_full_observation :
    ∃ k : Vertical model visible, k ≠ 1 ∧
      ¬ (∀ v z, ∃ z' : model.fiber v, k.val.val.2 ⟨v, z⟩ = ⟨v, z'⟩ ∧
        fullObservation.read v z' = fullObservation.read v z) := by
  obtain ⟨k, hk, hflip, _⟩ := swapping_squares
  refine ⟨k, hk, ?_⟩
  intro h
  obtain ⟨z', hz', hread⟩ := h false false
  rw [hflip] at hz'
  have he : true = z' := congrArg (fun s : State model => (s.2 : Bool)) hz'
  exact Bool.noConfusion (he.trans hread)

end TwoCycle
end SHIGURE.Holonomy

namespace SHIGURE.Holonomy.OneVertexTwoLoops

open CategoryTheory

/-!
## One vertex with two distinct named loops

This is the fixed example of
`ResearchLean/AG/ProtocolHolonomy/OneVertexTwoLoops.lean`, reconstructed using the
native protocol and lift of Definition 9.10. The sole vertex has the same Boolean
fiber before and after every visible change. The obstruction comes from exchanging
the original edge names: the identity edge action cannot intertwine with a
fixed-point-free transposition. Theorem 9.12 transfers this failure to its root
coordinates.

### Implementation notes

The quiver retains both Boolean edge names even though both endpoints are the sole
vertex. All permutations of those names form the visible group; their vertex action
is trivial, so faithfulness uses the edge action. Collapsing parallel edges would
lose the specified visible change. The unequal-fiber example above tests a different
failure of lifting. No Research import or finite search procedure is used here.
-/

/-- The graph of the fixed Research example has one vertex and two distinct named loops. -/
scoped instance quiver : Quiver PUnit.{1} where Hom _ _ := Bool

/-- The fixed example imposes no generating path equations beyond free-groupoid cancellation. -/
def noLaw : Law PUnit.{1} := fun {_ _} _ _ => False

/-- Definition 9.10 on the fixed Research example: false acts identically and true flips Bool.
Both edge actions are equivalences on the same fiber, with no additional assumptions. -/
def model : Model noLaw where
  fiber _ := Bool
  edge e := if e then Equiv.swap false true else Equiv.refl Bool
  respects := by intro _ _ _ _ h; exact h.elim

/-- The visible group fixes the vertex and permutes the two original edge names.
Faithfulness in Definition 9.10 is supplied by the named-edge action. -/
def visibleGroupAction : Visible noLaw (Equiv.Perm Bool) where
  vertexMap := 1
  edgeMap := fun g {_ _} e => g e
  edge_one := by intro _ _ e; exact HEq.rfl
  edge_mul := by intro _ _ _ _ e; exact HEq.rfl
  faithful := by
    intro g _ h
    ext e
    exact eq_of_heq (h (x := PUnit.unit) (y := PUnit.unit) e)
  preserves := by intro _ _ _ _ _ h; exact h.elim

/-- The fixed Research change exchanges the original false and true edge names. -/
def chosenSwap : Equiv.Perm Bool := Equiv.swap false true

/-- The sole vertex is its normalized root for the root coordinates of Theorem 9.12. -/
def roots : Roots noLaw Unit where
  component _ := ()
  root _ := PUnit.unit
  root_mem _ := rfl
  edge_mem _ := rfl
  path _ v _ := by cases v; exact 𝟙 _
  normalized _ := rfl

/-- Positive instance of Definition 9.10: the identity visible change has an actual lift
and therefore a solution of the root equations of Theorem 9.12. -/
theorem identity_lift_and_root_solution :
    Nonempty (Lift model visibleGroupAction 1) ∧
      Nonempty (RootData model visibleGroupAction roots 1) := by
  have ha := (liftable_iff model visibleGroupAction 1).mp
    (Liftable model visibleGroupAction).one_mem
  exact ⟨ha, ha.map (rootEquiv model visibleGroupAction roots 1)⟩

/-- The native Definition 9.10 lift has the same impossible false-edge square as
Research `oneLoopSwap_noLift`: its fiber bijection would produce a fixed point of
Boolean transposition. Every datum is constructed above, so no material premise remains. -/
theorem no_lift : ¬ Nonempty (Lift model visibleGroupAction chosenSwap) := by
  rintro ⟨a⟩
  have h := Equiv.congr_fun (a.natural (v := PUnit.unit) (w := PUnit.unit) false) false
  change a.atVertex PUnit.unit false =
    (Equiv.swap false true) (a.atVertex PUnit.unit false) at h
  cases hv : a.atVertex PUnit.unit false <;> simp [hv] at h

/-- Proposition 9.14 excludes the specified edge-name swap from the actual liftable subgroup. -/
theorem not_liftable : chosenSwap ∉ Liftable model visibleGroupAction := by
  intro h
  exact no_lift ((liftable_iff model visibleGroupAction _).mp h)

/-- Theorem 9.12 excludes root-coordinate solutions for the fixed Research edge-name swap. -/
theorem no_root_data : ¬ Nonempty (RootData model visibleGroupAction roots chosenSwap) := by
  intro h
  exact no_lift (h.map (rootEquiv model visibleGroupAction roots chosenSwap).symm)

end SHIGURE.Holonomy.OneVertexTwoLoops
