import Formal.SHIGURE.Part7.ChangePathsCosts.CostPathFamily
import Formal.SHIGURE.Part7.ChangePathsCosts.RenamedPathComparisons
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathEquations

/-! # Costs under primitive presentation isomorphisms (Proposition E.7)

## Implementation notes

The primitive records already include the states and witnessed rules passing
their laws. The remaining test on a path is the independent condition of E.1.
It can inspect all fixed identifications. Pointwise agreement of those tests
under the componentwise renaming is enough even for a family not closed
under isomorphism. No equivalence on paths or on optimal objects is input.

Cost preservation is first proved for every individual function, then for
finite sums indexed by two different naming sets. The total is summed over
the original step occurrences. The result applies to the unrestricted
disjoint union over all finite lengths.
-/

namespace SHIGURE.PathCostComparison

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.AdmissiblePathsCosts SHIGURE.TimedPaths

open scoped ENNReal

universe u v w z c ch d dh j q q'

noncomputable section

namespace Names

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{z} Y]
    (N : Names X Y) (P : ObjectProperty X) (Q : ObjectProperty Y)
    (h : ∀ x, P x ↔ Q (N.obj x))

/-- Restrict a change of names to exactly the independently accepted objects. -/
def restricted : Names P.FullSubcategory Q.FullSubcategory where
  obj :=
    { toFun x := ⟨N.obj x.obj, (h _).mp x.property⟩
      invFun y := ⟨N.obj.symm y.obj, (h _).mpr (by
        rw [N.obj.apply_symm_apply]
        exact y.property)⟩
      left_inv x := ObjectProperty.FullSubcategory.ext (N.obj.symm_apply_apply x.obj)
      right_inv y := ObjectProperty.FullSubcategory.ext (N.obj.apply_symm_apply y.obj) }
  arrows x y :=
    { toFun f := ObjectProperty.homMk (N.map f.hom)
      invFun g := ObjectProperty.homMk ((N.arrows x.obj y.obj).symm g.hom)
      left_inv f := ObjectProperty.hom_ext P ((N.arrows x.obj y.obj).symm_apply_apply f.hom)
      right_inv g := ObjectProperty.hom_ext Q ((N.arrows x.obj y.obj).apply_symm_apply g.hom) }

/-- Restriction to the two full subcategories preserves the given composition law. -/
theorem restricted_comp
    (hc : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z), N.map (f ≫ g) = N.map f ≫ N.map g)
    {x y z : P.FullSubcategory} (f : x ⟶ y) (g : y ⟶ z) :
    (N.restricted P Q h).map (f ≫ g) = (N.restricted P Q h).map f ≫ (N.restricted P Q h).map g :=
  ObjectProperty.hom_ext _ (hc f.hom g.hom)

end Names

variable {C : Type c} [Category.{ch} C] {D : Type d} [Category.{dh} D]
    {E : Type u} [Groupoid.{v} E] {V : Type w} [Groupoid.{z} V]
    {F : E ⥤ ChangeGroupoid C} {H : V ⥤ ChangeGroupoid D}

/-- Combine the named invariant fees at one occurrence of a rule. -/
def sumFees {Q : Type q} [Fintype Q] (c : Q → StepCost E) : StepCost E :=
  ofInvariant (fun e => ∑ i, ((c i).obj e).as)
    (fun _ _ h => Finset.sum_congr rfl fun i _ => comparison_cost (c i) h.hom)

namespace Renaming

variable (R : Renaming F H)

/-- The bijection of adjacent connection names at the specified pair of steps. -/
def connectionNames (e f : E) :
    ((F.obj e).of.right ≅ (F.obj f).of.left) ≃
      ((H.obj (R.steps.obj e)).of.right ≅ (H.obj (R.steps.obj f)).of.left) :=
  (coreArrows ((F ⋙ target C).obj e) ((F ⋙ source C).obj f)).trans
    ((R.states.arrows _ _).trans ((pre (R.tgt e)).trans
      ((post (R.src f)).trans (coreArrows _ _).symm)))

/-- Renaming each fee preserves the combined one-step cost, including the empty sum. -/
theorem sumFees_preserved {Q : Type q} {Q' : Type q'} [Fintype Q] [Fintype Q']
    (c : Q → StepCost E) (d : Q' → StepCost V) (idx : Q ≃ Q')
    (h : ∀ i e, ((d (idx i)).obj (R.steps.obj e)).as = ((c i).obj e).as) (e : E) :
    ((sumFees d).obj (R.steps.obj e)).as = ((sumFees c).obj e).as :=
  (Fintype.sum_equiv idx (fun i => ((c i).obj e).as)
    (fun k => ((d k).obj (R.steps.obj e)).as) (fun i => (h i e).symm)).symm

/-- Every individual cost function preserved on rules is preserved on all paths. -/
theorem paths_cost {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, R.states.obj ⟨a k⟩ ⟶ Core.mk (b k)) (c : StepCost E) (d : StepCost V)
    (hc : ∀ e, (d.obj (R.steps.obj e)).as = (c.obj e).as)
    (x : GeneralFixedPath F n pos a) :
    pathCost d (R.paths pos a b δ x).fst = pathCost c x.fst := by
  rw [pathCost_eq_sum, pathCost_eq_sum]
  exact Finset.sum_congr rfl (fun i _ => hc (x.fst.edge i))

variable (hs : ∀ {x y z : ModelGroupoid C} (f : x ⟶ y) (g : y ⟶ z),
      R.states.map (f ≫ g) = R.states.map f ≫ R.states.map g)
    (hl : ∀ {e f : E} (g : e ⟶ f), R.states.map ((F ⋙ source C).map g) ≫ R.src f =
      R.src e ≫ (H ⋙ source D).map (R.steps.map g))
    (ht : ∀ {e f : E} (g : e ⟶ f), (H ⋙ target D).map (R.steps.map g) ≫ R.tgt f =
      R.tgt e ≫ R.states.map ((F ⋙ target C).map g))
    (hr : ∀ {e f g : E} (u : e ⟶ f) (v : f ⟶ g),
      R.steps.map (u ≫ v) = R.steps.map u ≫ R.steps.map v)
    (a b : C) (a' b' : D) (δ : ∀ k, R.states.obj ⟨fixed a b k⟩ ⟶ Core.mk (fixed a' b' k))
    (allowed : Conditions F a b) (other : Conditions H a' b')
    (legal : ∀ n x, x ∈ allowed n ↔
      R.paths (position n) (fixed a b) (fixed a' b') δ x ∈ other n)

section Connections

variable {n : ℕ} (x : Between F a b (n + 1))

include hs in
/-- The connection read between adjacent rules is exactly its given new name. -/
theorem paths_connection (i : Fin n) :
    connection (R.paths (position (n + 1)) (fixed a b) (fixed a' b') δ x) i =
      R.connectionNames (x.fst.edge i.castSucc) (x.fst.edge i.succ) (connection x i) := by
  change ((R.tgt (x.fst.edge i.castSucc) ≫ R.states.map (endLeg x i.castSucc)) ≫
    (R.states.map (startLeg x i.succ) ≫ R.src (x.fst.edge i.succ))).iso =
    ((R.tgt (x.fst.edge i.castSucc) ≫
      R.states.map (endLeg x i.castSucc ≫ startLeg x i.succ)) ≫ R.src (x.fst.edge i.succ)).iso
  rw [hs]
  simp only [Category.assoc]

include hs in
/-- The first source comparison is inverted when transporting the initial identification. -/
theorem paths_initial :
    initialIso (R.paths (position (n + 1)) (fixed a b) (fixed a' b') δ x) =
      (Groupoid.inv (R.src (x.fst.edge 0)) ≫ R.states.map (show
        (F ⋙ source C).obj (x.fst.edge 0) ⟶ Core.mk a from ⟨initialIso x⟩) ≫ δ false).iso := by
  have hinv : R.states.map (Groupoid.inv (startLeg x 0)) =
      Groupoid.inv (R.states.map (startLeg x 0)) := by
    apply (cancel_epi (R.states.map (startLeg x 0))).mp
    rw [← hs, Groupoid.comp_inv, R.states.map_id hs, Groupoid.comp_inv]
  change (Groupoid.inv (R.states.map (startLeg x 0) ≫ R.src (x.fst.edge 0)) ≫
    (R.states.map (pinLeg x false) ≫ δ false)).iso =
    (Groupoid.inv (R.src (x.fst.edge 0)) ≫
      R.states.map (Groupoid.inv (startLeg x 0) ≫ pinLeg x false) ≫ δ false).iso
  rw [hs, hinv]
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]

include hs in
/-- The last target comparison is composed with the final identification. -/
theorem paths_final :
    finalIso (R.paths (position (n + 1)) (fixed a b) (fixed a' b') δ x) =
      (R.tgt (x.fst.edge (Fin.last n)) ≫ R.states.map (show
        (F ⋙ target C).obj (x.fst.edge (Fin.last n)) ⟶ Core.mk b from ⟨finalIso x⟩) ≫ δ true).iso := by
  change ((R.tgt (x.fst.edge (Fin.last n)) ≫ R.states.map (endLeg x (Fin.last n))) ≫
    (R.states.map (pinLeg x true) ≫ δ true)).iso =
    (R.tgt (x.fst.edge (Fin.last n)) ≫
      R.states.map (endLeg x (Fin.last n) ≫ pinLeg x true) ≫ δ true).iso
  rw [hs]
  simp only [Category.assoc]

end Connections

/-- Agreement on each primitive Law and evaluation test suffices for the two
independent conditions, even when the tests have different names. The hypotheses
compare the raw assignments before constructing any path morphisms. -/
theorem conditions_of_laws {I : ℕ → Type q} {I' : ℕ → Type q'}
    (idx : ∀ n, I n ≃ I' n)
    (test : ∀ n, I n → Rows F n (position n) (fixed a b) → Prop)
    (check : ∀ n, I' n → Rows H n (position n) (fixed a' b') → Prop)
    (source_spec : ∀ n x, x ∈ allowed n ↔ ∀ i, test n i (read x))
    (target_spec : ∀ n x, x ∈ other n ↔ ∀ i, check n i (read x))
    (rename : ∀ n i u, test n i u ↔ check n (idx n i)
      (R.tuples (position n) (fixed a b) (fixed a' b') δ u)) (n : ℕ) (x : Between F a b n) :
    x ∈ allowed n ↔ R.paths (position n) (fixed a b) (fixed a' b') δ x ∈ other n := by
  rw [source_spec, target_spec]
  change (∀ i, test n i (read x)) ↔ ∀ j, check n j
    (read (assemble (R.tuples (position n) (fixed a b) (fixed a' b') δ (read x))))
  rw [read_assemble]
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := (idx n).surjective j
    exact (rename n i _).mp (h i)
  · exact fun h i => (rename n i _).mpr (h (idx n i))

/-- The equivalence at each length keeps precisely the paths satisfying the laws. -/
def acceptedEquivalence (n : ℕ) : Accepted F a b allowed n ≌ Accepted H a' b' other n :=
  let N := R.pathNames hs hl ht (position n) (fixed a b) (fixed a' b') δ
  let P : ObjectProperty (Between F a b n) := fun x => x ∈ allowed n
  let Q : ObjectProperty (Between H a' b' n) := fun x => x ∈ other n
  (N.restricted P Q (legal n)).equivalence (N.restricted_comp P Q (legal n)
    (R.pathNames_comp hs hl ht (position n) (fixed a b) (fixed a' b') δ hr))

/-- Every accepted comparison still acts by its original componentwise renaming. -/
theorem acceptedEquivalence_map {n : ℕ} {x y : Accepted F a b allowed n} (f : x ⟶ y) :
    ((R.acceptedEquivalence hs hl ht hr a b a' b' δ allowed other legal n).functor.map f).hom =
      (R.pathNames hs hl ht (position n) (fixed a b) (fixed a' b') δ).map f.hom := rfl

/-- Read back an accepted path by the inverse primitive name changes. -/
theorem acceptedEquivalence_inverse {n : ℕ} (y : Accepted H a' b' other n) :
    ((R.acceptedEquivalence hs hl ht hr a b a' b' δ allowed other legal n).inverse.obj y).obj =
      (R.paths (position n) (fixed a b) (fixed a' b') δ).symm y.obj := rfl

/-- Proposition E.7, the full comparison constructed on all finite lengths. -/
def familyEquivalence : Family F a b allowed ≌ Family H a' b' other :=
  ByLength.equivalence (R.acceptedEquivalence hs hl ht hr a b a' b' δ allowed other legal)

/-- The comparison uses the same length and all the stated primitive object names. -/
theorem familyEquivalence_obj (x : Family F a b allowed) :
    (R.familyEquivalence hs hl ht hr a b a' b' δ allowed other legal).functor.obj x =
      ⟨x.1, R.paths (position x.1) (fixed a b) (fixed a' b') δ x.2.obj,
        (legal x.1 _).mp x.2.property⟩ := rfl

variable (c : StepCost E) (d : StepCost V)
    (hc : ∀ e, (d.obj (R.steps.obj e)).as = (c.obj e).as)

include hc in
/-- The constructed equivalence has the required E.1 cost preservation. -/
theorem family_cost (x : Family F a b allowed) :
    pathCost d ((R.familyEquivalence hs hl ht hr a b a' b' δ allowed other legal).functor.obj
      x).2.obj.fst = pathCost c x.2.obj.fst :=
  R.paths_cost (position x.1) (fixed a b) (fixed a' b') δ c d hc x.2.obj

/-- Build the cost-preserving equivalence of Proposition E.7 directly from
the primitive comparison laws, individual tuple tests and individual charges.
Neither agreement on whole paths nor preservation of their totals is assumed. -/
def fromPresentation {I : ℕ → Type q} {I' : ℕ → Type q'}
    (idx : ∀ n, I n ≃ I' n)
    (test : ∀ n, I n → Rows F n (position n) (fixed a b) → Prop)
    (check : ∀ n, I' n → Rows H n (position n) (fixed a' b') → Prop)
    (source_spec : ∀ n x, x ∈ allowed n ↔ ∀ i, test n i (read x))
    (target_spec : ∀ n x, x ∈ other n ↔ ∀ i, check n i (read x))
    (rename : ∀ n i u, test n i u ↔ check n (idx n i)
      (R.tuples (position n) (fixed a b) (fixed a' b') δ u))
    {Q : Type*} {Q' : Type*} [Fintype Q] [Fintype Q']
    (price : Q → StepCost E) (charge : Q' → StepCost V)
    (fee : Q ≃ Q')
    (fees : ∀ i e, ((charge (fee i)).obj (R.steps.obj e)).as = ((price i).obj e).as) :
    {A : Family F a b allowed ≌ Family H a' b' other //
      ∀ x, pathCost (sumFees charge) (A.functor.obj x).2.obj.fst =
        pathCost (sumFees price) x.2.obj.fst} :=
  let tests := R.conditions_of_laws a b a' b' δ allowed other idx test check
    source_spec target_spec rename
  ⟨R.familyEquivalence hs hl ht hr a b a' b' δ allowed other tests,
    R.family_cost hs hl ht hr a b a' b' δ allowed other tests (sumFees price)
      (sumFees charge) (R.sumFees_preserved price charge fee fees)⟩

include hs hl ht hr legal hc in
/-- The original E.1 value sets agree by the primitive data of Proposition E.7. -/
theorem costs_eq : costs c F a b allowed = costs d H a' b' other :=
  paths_costs_eq F a b allowed H a' b' other c d
    (R.familyEquivalence hs hl ht hr a b a' b' δ allowed other legal)
    (R.family_cost hs hl ht hr a b a' b' δ allowed other legal c d hc)

include hs hl ht hr legal hc in
/-- Equality of the actual E.1 distances under the primitive change of names. -/
theorem distance_eq : distance c F a b allowed = distance d H a' b' other :=
  congrArg sInf (R.costs_eq hs hl ht hr a b a' b' δ allowed other legal c d hc)

/-- Proposition E.7. The given primitive isomorphism of presentations induces
an equivalence on the full groupoids attaining the E.1 distances. -/
def optimalEquivalence :
    (minimum (total F a b allowed c)).FullSubcategory ≌
      (minimum (total H a' b' other d)).FullSubcategory :=
  optimalPaths F a b allowed H a' b' other c d
    (R.familyEquivalence hs hl ht hr a b a' b' δ allowed other legal)
    (R.family_cost hs hl ht hr a b a' b' δ allowed other legal c d hc)

end Renaming

end

end SHIGURE.PathCostComparison
