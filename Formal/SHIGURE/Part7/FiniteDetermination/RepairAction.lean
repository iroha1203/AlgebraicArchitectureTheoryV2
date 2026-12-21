import Formal.SHIGURE.Part6.RepairObservation.Network.Linear
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Endomorphism

/-! # Changes of coordinates for the full action in Theorem 23.2

## Implementation notes

We use the action category of Proposition 21.2 in both coordinate systems.
The forward and backward functors act separately on full correction vectors
and on full labels. Strict inverse identities record the equality of parallel
arrows after a round trip. The automorphism calculation uses the kernel of
the action, since an image parametrization could identify distinct labels.
-/

namespace SHIGURE.RepairMatrices

open CategoryTheory SHIGURE.Ariadne.EquationAction

/-- A minimal action of (21.1) where a zero effect admits both an identity and a
distinct automorphism. This tests the full labels in the groupoid of Proposition 21.2. -/
theorem distinct_translations (K : Type*) [Field K] :
    ∃ (x : Fiber (0 : K →ₗ[K] K) (0 : K →ₗ[K] K) (fun _ => rfl) 0)
      (f : x ⟶ x), label (𝟙 x) = 0 ∧ label f = 1 ∧ f ≠ 𝟙 x := by
  let x := points (0 : K →ₗ[K] K) (0 : K →ₗ[K] K) (fun _ => rfl) 0 ⟨0, rfl⟩
  let f := move x x 1 (by rw [LinearMap.zero_apply, add_zero])
  refine ⟨x, f, label_id x, rfl, fun he => ?_⟩
  exact one_ne_zero (show (1 : K) = 0 from congrArg label he)

section

variable {K V H Y V' H' Y' : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H] [AddCommGroup Y] [Module K Y]
  [AddCommGroup V'] [Module K V'] [AddCommGroup H'] [Module K H'] [AddCommGroup Y'] [Module K Y']
  {D : H →ₗ[K] Y} {d : V →ₗ[K] H} {r : Y} {D' : H' →ₗ[K] Y'} {d' : V' →ₗ[K] H'} {r' : Y'}
  (a : V ≃ₗ[K] V') (b : H ≃ₗ[K] H')
  (eqn : ∀ h, D h = r ↔ D' (b h) = r') (effect : ∀ t, b (d t) = d' (a t))
  (hd : ∀ t, D (d t) = 0) (hd' : ∀ t, D' (d' t) = 0)

/-- Map the fiber of (21.1) through two specified linear isomorphisms.
The two compatibility equations will be proved for the computed bases. -/
def mapAction : Fiber D d hd r ⥤ Fiber D' d' hd' r' where
  obj x := points D' d' hd' r' ⟨b (value x), (eqn _).mp (equation x)⟩
  map {x y} f := move _ _ (a (label f)) (by
    change b (value y) = b (value x) + d' (a (label f))
    rw [target f, map_add, effect])
  map_id x := by
    apply hom_ext
    rw [label_move, label_id, label_id, map_zero]
  map_comp f g := by
    apply hom_ext
    exact map_add a (label g) (label f)

/-- The change of coordinates acts by the supplied correction map on each object. -/
theorem mapAction_value (x : Fiber D d hd r) :
    value ((mapAction a b eqn effect hd hd').obj x) = b (value x) := rfl

/-- The change acts by the full label map, including nonzero labels with zero effect. -/
theorem mapAction_label {x y : Fiber D d hd r} (f : x ⟶ y) :
    label ((mapAction a b eqn effect hd hd').map f) = a (label f) := rfl

/-- Exact recovery of both objects and arrows after changing coordinates in (21.1). -/
def actionEquivalence : Fiber D d hd r ≌ Fiber D' d' hd' r' := by
  let forward := mapAction a b eqn effect hd hd'
  let backward := mapAction a.symm b.symm
    (D := D') (d := d') (r := r') (D' := D) (d' := d) (r' := r)
    (fun h => by rw [eqn, b.apply_symm_apply])
    (fun t => by apply b.injective; rw [b.apply_symm_apply, effect, a.apply_symm_apply]) hd' hd
  have left : forward ⋙ backward = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun x => value_injective (b.symm_apply_apply (value x))) ?_
    intro x y f
    apply hom_ext
    rw [label_comp, label_comp, label_eqToHom, label_eqToHom, zero_add, add_zero]
    exact a.symm_apply_apply (label f)
  have right : backward ⋙ forward = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun x => value_injective (b.apply_symm_apply (value x))) ?_
    intro x y f
    apply hom_ext
    rw [label_comp, label_comp, label_eqToHom, label_eqToHom, zero_add, add_zero]
    exact a.apply_symm_apply (label f)
  exact CategoryTheory.Equivalence.mk forward backward (eqToIso left.symm) (eqToIso right)

/-- The equivalence recovers each solution object strictly and preserves its value. -/
theorem actionEquivalence_bijective :
    Function.Bijective (actionEquivalence a b eqn effect hd hd').functor.obj := by
  constructor
  · intro x y he
    apply value_injective
    exact b.injective (congrArg value he)
  · intro y
    refine ⟨(actionEquivalence a b eqn effect hd hd').inverse.obj y, ?_⟩
    exact value_injective (b.apply_symm_apply (value y))

/-- Forward objects use the specified correction decoder. -/
theorem actionEquivalence_value (x : Fiber D d hd r) :
    value ((actionEquivalence a b eqn effect hd hd').functor.obj x) = b (value x) := rfl

/-- Forward arrows use the specified full vertex decoder. -/
theorem actionEquivalence_label {x y : Fiber D d hd r} (f : x ⟶ y) :
    label ((actionEquivalence a b eqn effect hd hd').functor.map f) = a (label f) := rfl

end

section

variable {K V H Y : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H] [AddCommGroup Y] [Module K Y]
  {D : H →ₗ[K] Y} {d : V →ₗ[K] H} {hd : ∀ t, D (d t) = 0} {r : Y}

/-- In the full solution action of Proposition 21.2, the stabilizer at each object is
the additive kernel of the label map, with group multiplication given by composition. -/
def stabilizerEquiv (x : Fiber D d hd r) :
    Multiplicative (LinearMap.ker d) ≃* Aut x where
  toFun t := (Groupoid.isoEquivHom x x).symm
    (move x x t.toAdd.val (by rw [show d t.toAdd.val = 0 from t.toAdd.property, add_zero]))
  invFun f := Multiplicative.ofAdd ⟨label f.hom,
    add_left_cancel ((target f.hom).symm.trans (add_zero _).symm)⟩
  left_inv _ := rfl
  right_inv _ := Aut.ext (hom_ext rfl)
  map_mul' _ _ := Aut.ext (hom_ext rfl)

/-- Stabilizer coordinates give exactly the original reidentification, as required in 23.2. -/
theorem stabilizerEquiv_label (x : Fiber D d hd r) (t : LinearMap.ker d) :
    label (stabilizerEquiv x (.ofAdd t)).hom = t.val := rfl

end

end SHIGURE.RepairMatrices
