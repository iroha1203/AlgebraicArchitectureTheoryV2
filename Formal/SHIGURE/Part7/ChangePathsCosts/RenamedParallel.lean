import Formal.SHIGURE.Part7.ChangePathsCosts.RenamedPathCosts

/-!
# Renaming the parallel rules in E.1 (Proposition E.7)

A permutation of the natural numbers changes both the single selected rule and the
coordinate at which its price is read. The target comparison is allowed to act on the
natural numbers, so each renamed primitive square commutes.

## Implementation notes

We use the original parallel changes and their endpoint witnesses. Keeping only a set
of label values would lose the source and target comparisons needed by
`Renaming.fromPresentation`. Testing one position at a time lets the same construction
handle paths of any length. The classification of paths in E.1 is only used to compute
the value set independently and to exhibit failure with a stale fee.
-/

namespace SHIGURE.PathCostComparison.Reindex

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.AdmissiblePathsCosts SHIGURE.AdmissiblePathsCosts.Parallel SHIGURE.TimedPaths
open scoped ENNReal

noncomputable section

variable (p : Equiv.Perm ℕ)

/-- Rename each discrete step and transport the equality witnessing a comparison. -/
def names : Names (Discrete ℕ) (Discrete ℕ) where
  obj := {
    toFun x := ⟨p x.as⟩
    invFun y := ⟨p.symm y.as⟩
    left_inv x := by change Discrete.mk (p.symm (p x.as)) = x; rw [p.symm_apply_apply]
    right_inv y := by change Discrete.mk (p (p.symm y.as)) = y; rw [p.apply_symm_apply] }
  arrows x y := {
    toFun f := eqToHom (congrArg (fun a => Discrete.mk (p a)) (Discrete.eq_of_hom f))
    invFun g := eqToHom (congrArg Discrete.mk (p.injective (Discrete.eq_of_hom g)))
    left_inv _ := Subsingleton.elim _ _
    right_inv _ := Subsingleton.elim _ _ }

/-- Keep the states and compensate for the permutation at the target of each step. -/
def rename : Renaming rules rules where
  states := ⟨Equiv.refl _, fun _ _ => Equiv.refl _⟩
  steps := names p
  src _ := 𝟙 _
  tgt _ := ⟨p.symm.toIso⟩

/-- Following a renamed rule by the target comparison recovers the original arrow. -/
theorem primitive (n : ℕ) :
    arrow (p n) ≫ ((rename p).tgt ⟨n⟩).iso.hom = arrow n := by
  ext u
  exact p.symm_apply_apply n

/-- The source comparison is natural for all step comparisons. -/
theorem source_eq {e f : Discrete ℕ} (g : e ⟶ f) :
    (rename p).states.map ((rules ⋙ source Type).map g) ≫ (rename p).src f =
      (rename p).src e ≫ (rules ⋙ source Type).map ((rename p).steps.map g) := by
  have he : e = f := congrArg Discrete.mk (Discrete.eq_of_hom g)
  subst f
  rw [Subsingleton.elim g (𝟙 e), Subsingleton.elim ((rename p).steps.map (𝟙 e)) (𝟙 _)]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The target comparison is natural for all step comparisons. -/
theorem target_eq {e f : Discrete ℕ} (g : e ⟶ f) :
    (rules ⋙ target Type).map ((rename p).steps.map g) ≫ (rename p).tgt f =
      (rename p).tgt e ≫ (rename p).states.map ((rules ⋙ target Type).map g) := by
  have he : e = f := congrArg Discrete.mk (Discrete.eq_of_hom g)
  subst f
  rw [Subsingleton.elim g (𝟙 e), Subsingleton.elim ((rename p).steps.map (𝟙 e)) (𝟙 _)]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The two specified endpoints keep their names. -/
def pins (k : Bool) : (rename p).states.obj ⟨fixed Unit ℕ k⟩ ⟶ Core.mk (fixed Unit ℕ k) :=
  𝟙 _

/-- At each position, require the fixed label `m`. -/
def selected (m : ℕ) : Conditions rules Unit ℕ := fun n =>
  {x | ∀ i : Fin n, (x.fst.edge i).as = m}

/-- Charge the original price at the inverse image of the new label. -/
def charge : StepCost (Discrete ℕ) :=
  Discrete.functor fun m => fee.obj ⟨p.symm m⟩

/-- Transport preserves each primitive price. -/
theorem charge_eq (e : Discrete ℕ) :
    ((charge p).obj ((rename p).steps.obj e)).as = (fee.obj e).as := by
  change (fee.obj ⟨p.symm (p e.as)⟩).as = _
  rw [p.symm_apply_apply]

/-- The constraint on one entry of the tuple presentation. -/
def tests (m n : ℕ) (i : Fin n) (x : Rows rules n (position n) (fixed Unit ℕ)) : Prop :=
  (x.2.1 i).as = m

/-- The actual comparison of admissible families with preservation of the total charge. -/
def transfer (m : ℕ) :=
  (rename p).fromPresentation (fun _ _ => rfl) (source_eq p) (target_eq p)
    (fun _ _ => Subsingleton.elim _ _) Unit ℕ Unit ℕ (pins p) (selected m) (selected (p m))
    (I := Fin) (I' := Fin) (fun _ => Equiv.refl _) (tests m) (tests (p m))
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ i x => show (x.2.1 i).as = m ↔ p (x.2.1 i).as = p m from
      p.injective.eq_iff.symm)
    (fun _ : Unit => fee) (fun _ : Unit => charge p) (Equiv.refl _) (fun _ => charge_eq p)

/-- One tuple passes the position test and the adjacent label fails it. -/
theorem tests_pair :
    tests 0 1 0 (read (direct 0)) ∧ ¬ tests 0 1 0 (read (direct 1)) :=
  ⟨rfl, fun h => Nat.one_ne_zero h⟩

/-- The required label also characterizes acceptance of a direct path. -/
theorem selected_test (m n : ℕ) :
    direct n ∈ selected m 1 ↔ n = m :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- The two direct paths give both truth values for the same path condition. -/
theorem selected_pair :
    direct 0 ∈ selected 0 1 ∧ direct 1 ∉ selected 0 1 :=
  ⟨(selected_test _ _).mpr rfl, fun h => Nat.one_ne_zero ((selected_test _ _).mp h)⟩

/-- Choosing one rule makes its own price the only attainable total. -/
theorem selected_costs (c : StepCost (Discrete ℕ)) (m : ℕ) :
    costs c rules Unit ℕ (selected m) = {(c.obj ⟨m⟩).as} := by
  ext r
  constructor
  · rintro ⟨n, x, h, rfl⟩
    have hn := length_eq_one x
    subst n
    rw [Set.mem_singleton_iff, pathCost_one]
    have he : x.fst.edge 0 = ⟨m⟩ := congrArg Discrete.mk (h 0)
    rw [he]
  · rintro (rfl : r = _)
    exact ⟨1, direct m, (selected_test _ _).mpr rfl, pathCost_one c _⟩

/-- Summing over one price list recovers the original path cost. -/
private theorem single_charge (c : StepCost (Discrete ℕ)) {n : ℕ}
    (x : GeneralChangePath rules n) :
    pathCost (sumFees (fun _ : Unit => c)) x = pathCost c x := by
  rw [pathCost_eq_sum, pathCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ _ : Unit, (c.obj (x.edge i)).as) = _
  simp

/-- The comparison constructed from the renamed tests and fees preserves all totals. -/
theorem cost_sets (m : ℕ) :
    costs fee rules Unit ℕ (selected m) = costs (charge p) rules Unit ℕ (selected (p m)) := by
  refine paths_costs_eq _ _ _ _ _ _ _ _ _ _ (transfer p m).val ?_
  intro x
  have h := (transfer p m).property x
  rw [single_charge, single_charge] at h
  exact h

/-- Swapping the first two labels and their prices preserves the attainable totals.
Keeping the original charges yields different singleton sets. -/
theorem swap_test :
    let e := Equiv.swap (0 : ℕ) 1
    costs fee rules Unit ℕ (selected 0) = costs (charge e) rules Unit ℕ (selected 1) ∧
    costs fee rules Unit ℕ (selected 0) ≠ costs fee rules Unit ℕ (selected 1) := by
  intro e
  have he : e 0 = 1 := Equiv.swap_apply_left _ _
  refine ⟨he ▸ cost_sets e 0, ?_⟩
  rw [selected_costs, selected_costs]
  rw [(fee_spec 0).1, (fee_spec 1).1]
  norm_num
  exact (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two).ne'

end

end SHIGURE.PathCostComparison.Reindex
