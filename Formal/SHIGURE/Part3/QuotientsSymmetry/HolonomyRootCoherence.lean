import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyLifts

/-! # Change of roots for the holonomy torsor

In Proposition 9.15 the root coordinates of both the lift and its vertical translator
vary. Evaluation of one actual vertical change at two roots identifies the comparison
on translators with conjugation by the transport along any path joining those roots.
-/

namespace SHIGURE.Holonomy

open CategoryTheory
universe u v t

variable {V : Type u} [Quiver.{v} V] {R : Law V} {G : Type t} [Group G]
variable (X : Model R) (A : Visible R G) {J : Type*} (D D' D'' : Roots R J)

/-- On a liftable projection fiber the mathlib action of the opposite kernel is simply
transitive. Its unique scalar from one point to another is the translator of Proposition 9.14. -/
theorem changeFiber_smul_torsor (g : Liftable X A) :
    Nonempty (ChangeFiber X A g.val) ∧ ∀ a b : ChangeFiber X A g.val,
      ∃! k : (Vertical X A)ᵐᵒᵖ, k • a = b := by
  obtain ⟨h, trans⟩ := lift_torsor X A g
  refine ⟨h, fun a b => ?_⟩
  obtain ⟨k, hk, hu⟩ := trans a b
  exact ⟨MulOpposite.op k, hk, fun l hl => MulOpposite.unop_injective (hu l.unop hl)⟩

/-- Use the root evaluation of Corollary 9.13 as coordinates for an actual vertical change. -/
noncomputable def verticalCoordinates : Vertical X A ≃* Centralizers X D :=
  (vertical_centralizers X A D).choose

/-- The centralizer coordinate in (9.11) acts on each root fiber by the original state map. -/
theorem verticalCoordinates_apply (k : Vertical X A) (j : J) (z : X.fiber (D.root j)) :
    k.val.val.2 ⟨D.root j, z⟩ = ⟨D.root j, (verticalCoordinates X A D k j).val z⟩ :=
  (vertical_centralizers X A D).choose_spec k j z

/-- Conjugation along the supplied connecting paths gives the centralizer comparison of
Proposition 9.15. Its definition uses only the two root systems and the path action. -/
noncomputable def changeCentralizers (q : ∀ j, Path R (D.root j) (D'.root j)) :
    Centralizers X D ≃* Centralizers X D' :=
  (centralizers_changeRoots X D D' q).choose

/-- On each factor the change of centralizers in Proposition 9.15 is conjugation by the
transport of the chosen path between the roots. -/
theorem changeCentralizers_apply (q : ∀ j, Path R (D.root j) (D'.root j))
    (c : Centralizers X D) (j : J) :
    (changeCentralizers X D D' q c j).val =
      ((X.transport (q j)).symm.trans (c j).val).trans (X.transport (q j)) :=
  (centralizers_changeRoots X D D' q).choose_spec c j

/-- Compare the lift of a vertical state map with the lift of the identity state map.
Both cover the same visible element, so the resulting fiber permutations commute with
transport along every presented path. -/
private theorem vertical_family (k : Vertical X A) :
    ∃ f : ∀ v, Equiv.Perm (X.fiber v),
      (∀ v z, k.val.val.2 ⟨v, z⟩ = ⟨v, f v z⟩) ∧
      ∀ {u v : V} (p : Path R u v) z, f v (X.transport p z) = X.transport p (f u z) := by
  obtain ⟨L, hL⟩ := lift_fiber_equivalence X A 1
  obtain ⟨a₀, h₀⟩ := identity_lift_exists X A
  let a := L.symm k
  refine ⟨fun v => (a.atVertex v).trans (a₀.atVertex v).symm, ?_, ?_⟩
  · intro v z
    have h := hL a v z
    rw [show L a = k from L.apply_symm_apply _] at h
    exact h.trans (by simpa using (h₀ v ((a₀.atVertex v).symm (a.atVertex v z))).symm)
  · intro u v p z
    apply (a₀.atVertex v).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Lift.natural_path]

/-- The square between (9.11) and (9.13) commutes. Evaluating the same actual kernel
element at the new roots gives precisely the prescribed conjugates of its old evaluations. -/
theorem changeCentralizers_verticalCoordinates (q : ∀ j, Path R (D.root j) (D'.root j))
    (k : Vertical X A) :
    changeCentralizers X D D' q (verticalCoordinates X A D k) = verticalCoordinates X A D' k := by
  obtain ⟨f, hf, hp⟩ := vertical_family X A k
  have atRoot (S : Roots R J) (j : J) (z : X.fiber (S.root j)) :
      (verticalCoordinates X A S k j).val z = f (S.root j) z :=
    sigma_mk_injective ((verticalCoordinates_apply X A S k j z).symm.trans (hf _ z))
  funext j
  apply Subtype.ext
  apply Equiv.ext
  intro z
  rw [changeCentralizers_apply, Equiv.trans_apply, Equiv.trans_apply, atRoot, atRoot, ← hp]
  rw [Equiv.apply_symm_apply]

/-- Reading a projection-fiber element at the root gives the actual state formula for the
coordinates used in Proposition 9.15. -/
private theorem fiberRoot_apply {g : G} (a : ChangeFiber X A g) (j : J) (z : X.fiber (D.root j)) :
    a.val.val.2 ⟨D.root j, z⟩ =
      ⟨A.vertexMap g (D.root j), (fiberRootEquiv X A D g a).atRoot j z⟩ := by
  let L := (lift_fiber_equivalence X A g).choose
  have h := (lift_fiber_equivalence X A g).choose_spec (L.symm a) (D.root j) z
  change (L (L.symm a)).val.val.2 _ = _ at h
  rw [L.apply_symm_apply] at h
  exact h

/-- Express the right action of Proposition 9.14 in the root coordinates of Proposition 9.15.
The scalar is reconstructed from its centralizer coordinates and acts on the projection fiber. -/
noncomputable def rootRightAction {g : G} (b : RootData X A D g) (c : Centralizers X D) :
    RootData X A D g :=
  fiberRootEquiv X A D g (MulOpposite.op ((verticalCoordinates X A D).symm c) •
    (fiberRootEquiv X A D g).symm b)

/-- At a root, right translation precomposes the lift by the corresponding centralizer
permutation. This identifies the coordinate action with composition of actual changes. -/
theorem rootRightAction_atRoot {g : G} (b : RootData X A D g) (c : Centralizers X D) (j : J) :
    (rootRightAction X A D b c).atRoot j = (c j).val.trans (b.atRoot j) := by
  let a := (fiberRootEquiv X A D g).symm b
  let k := (verticalCoordinates X A D).symm c
  have hk (z : X.fiber (D.root j)) :
      k.val.val.2 ⟨D.root j, z⟩ = ⟨D.root j, (c j).val z⟩ := by
    simpa only [k, MulEquiv.apply_symm_apply] using verticalCoordinates_apply X A D k j z
  have ha (z : X.fiber (D.root j)) :
      a.val.val.2 ⟨D.root j, z⟩ = ⟨A.vertexMap g (D.root j), b.atRoot j z⟩ := by
    simpa only [a, Equiv.apply_symm_apply] using fiberRoot_apply X A D a j z
  apply Equiv.ext
  intro z
  apply sigma_mk_injective (i := A.vertexMap g (D.root j))
  exact (fiberRoot_apply X A D (MulOpposite.op k • a) j z).symm.trans
    ((congrArg a.val.val.2 (hk z)).trans (ha _))

/-- Proposition 9.15 transports both arguments of the torsor action. The lift changes by
(9.13), and the translator changes by the conjugations along the same connecting paths. -/
theorem changeRoots_rootRightAction {g : G} (q : ∀ j, Path R (D.root j) (D'.root j))
    (b : RootData X A D g) (c : Centralizers X D) :
    changeRoots X A D D' g (rootRightAction X A D b c) =
      rootRightAction X A D' (changeRoots X A D D' g b) (changeCentralizers X D D' q c) := by
  have hk : (verticalCoordinates X A D').symm (changeCentralizers X D D' q c) =
      (verticalCoordinates X A D).symm c := by
    apply (verticalCoordinates X A D').injective
    rw [MulEquiv.apply_symm_apply, ← changeCentralizers_verticalCoordinates X A D D' q,
      MulEquiv.apply_symm_apply]
  simp [rootRightAction, hk, fiberRootEquiv, changeRoots]

/-- In Proposition 9.15 a second restriction and reconstruction cancel, so changing
root data twice agrees with changing directly from the first choice to the third. -/
theorem changeRoots_comp {g : G} (b : RootData X A D g) :
    changeRoots X A D' D'' g (changeRoots X A D D' g b) = changeRoots X A D D'' g b := by
  simp [changeRoots]

/-- For two successive choices in Proposition 9.15, equation (9.13) uses the composite
of their connecting paths and its image under the visible change. -/
theorem changeRoots_comp_formula {g : G} (b : RootData X A D g)
    (q : ∀ j, Path R (D.root j) (D'.root j)) (p : ∀ j, Path R (D'.root j) (D''.root j))
    (j : J) : (changeRoots X A D' D'' g (changeRoots X A D D' g b)).atRoot j =
      ((X.transport (q j ≫ p j)).symm.trans (b.atRoot j)).trans
        (X.transport (A.mapPath g (q j ≫ p j))) := by
  rw [changeRoots_comp]
  exact changeRoots_formula X A D D'' g b (fun j => q j ≫ p j) j

/-- Changing root coordinates twice agrees on labelled changes by the composition law
of Proposition 9.15 on each fixed visible fiber. -/
theorem compareCoordinates_comp (b : RootChange X A D) :
    compareCoordinates X A D' D'' (compareCoordinates X A D D' b) =
      compareCoordinates X A D D'' b := by
  rcases b with ⟨g, b⟩
  exact congrArg (Sigma.mk g) (changeRoots_comp X A D D' D'' b)

/-- Conjugating a centralizer along two successive paths agrees with conjugating along
their composite. This compares the actual connecting paths in Proposition 9.15. -/
theorem changeCentralizers_comp (q : ∀ j, Path R (D.root j) (D'.root j))
    (p : ∀ j, Path R (D'.root j) (D''.root j)) (c : Centralizers X D) :
    changeCentralizers X D' D'' p (changeCentralizers X D D' q c) =
      changeCentralizers X D D'' (fun j => q j ≫ p j) c := by
  funext j
  apply Subtype.ext
  apply Equiv.ext
  intro z
  rw [changeCentralizers_apply, changeCentralizers_apply, changeCentralizers_apply,
    Model.transport_comp]
  rfl

end SHIGURE.Holonomy
