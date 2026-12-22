import Formal.SHIGURE.Part7.LocalReconstruction.LedgerPhaseExecution

/-! # Exact recovery at the fixed single ledger in Example 22.6

## Implementation notes

The fixed atomic ledger has only one self-comparison. Hence its
chosen identification can be recovered even on objects of the actual
endpoint fiber. The discrete evaluation adds no further choice.
This proves exact reconstruction from graph trials and from points of
the localized coordinate ring, with equality after change of scalars.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Phase.FixedLedger

open CategoryTheory ConstrainedChanges SemanticChanges ConstrainedChanges.PhaseLedger
open scoped SHIGURE.ConstrainedChanges.PhaseLedger

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Into a rigid endpoint all identifications of a given object agree. -/
private theorem endpoint_ext {C D : Type*} [Groupoid.{v} C] [Category* D] {F : C ⥤ D} {a : D}
    (r : ∀ f g : a ⟶ a, f = g) {x y : EndpointFiber F a} (h : x.fst = y.fst) : x = y := by
  obtain ⟨x, ⟨⟨⟩⟩, i⟩ := x
  obtain ⟨y, ⟨⟨⟩⟩, j⟩ := y
  change x = y at h
  subst y
  have e : i = j := Iso.ext ((cancel_epi i.inv).mp (r _ _))
  subst j
  rfl

/-- A discrete value witness is determined once its projection is known. -/
private theorem value_ext {C : Type*} [Groupoid.{v} C] {E : Type*}
    {F : C ⥤ Discrete E} {V : Set E} {x y : EvaluatedFiber F V} (f : x ⟶ y)
    (h : x.fst = y.fst) : x = y := by
  have k : x.snd = y.snd := Discrete.ext (Discrete.eq_of_hom f.snd)
  obtain ⟨x, a, i⟩ := x
  obtain ⟨y, b, j⟩ := y
  change x = y at h
  change a = b at k
  subst y
  subst b
  have e : i = j := Iso.ext (Subsingleton.elim _ _)
  subst j
  rfl

/-- A comparison forces equality even of both original fiber witnesses. -/
theorem eq_of_comparison {x y : FinishSingleLedgerUnitFiber R} (f : x ⟶ y) : x = y :=
  value_ext f (endpoint_ext (singleLedgerPartI_core_hom_eq R) (finishAdmitted_eq_of_hom R f.fst.fst))

/-- The table reading separates all solutions in the original fiber. -/
theorem record_injective : Function.Injective (record (R := R)) := by
  intro x y h
  exact eq_of_comparison ((equivalence R).fullyFaithfulFunctor.preimage (Discrete.eqToHom h))

/-- Every table has an explicit inverse obtained by evaluating the localized point. -/
def tables (R : Type u) [CommRing R] : FinishSingleLedgerUnitFiber R ≃ Evaluated R where
  toFun := record
  invFun W := finishSingleLedgerUnitPoint R R ((points R R).symm W)
  right_inv W := (point_record R _).trans ((points R R).apply_symm_apply W)
  left_inv x := record_injective ((point_record R _).trans ((points R R).apply_symm_apply (record x)))

/-- No choice of representative remains in the inverse to the categorical reading. -/
theorem inverse_eq (W : Evaluated R) :
    (equivalence R).inverse.obj (Discrete.mk W) = (tables R).symm W := by
  apply record_injective
  exact (Discrete.eq_of_hom ((equivalence R).counitIso.app (Discrete.mk W)).hom).trans
    ((tables R).apply_symm_apply W).symm

/-- The two trial values suffice even for equality in the original fiber. -/
theorem trials_complete {x y : FinishSingleLedgerUnitFiber R} :
    trials (record x) = trials (record y) ↔ x = y :=
  (trials_injective.comp record_injective).eq_iff

/-- The pair of measured values admits exactly one solution precisely
on the two-unit locus, over any commutative coefficient ring. -/
theorem trials_iff (d m : R) :
    (∃! x : FinishSingleLedgerUnitFiber R, trials (record x) = (d, m)) ↔
      IsUnit d ∧ IsUnit m := by
  constructor
  · rintro ⟨x, e, _⟩
    rw [trials_eq] at e
    have k : IsUnit ((record x).val.raw.slots.value 0) ∧
        IsUnit ((record x).val.raw.slots.value 1) := (record x).property
    rwa [show (record x).val.raw.slots.value 0 = d from congrArg Prod.fst e,
      show (record x).val.raw.slots.value 1 = m from congrArg Prod.snd e] at k
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    let x := (tables R).symm (Evaluated.units (a, b))
    have e : record x = Evaluated.units (a, b) := (tables R).apply_symm_apply _
    have q : trials (record x) = (a.val, b.val) := by
      rw [e, trials_eq]
      rfl
    exact ⟨x, q, fun y f => trials_complete.mp (f.trans q.symm)⟩

/-- The full Hom set is the equality test on the two graph queries. -/
def trialComparisons (x y : FinishSingleLedgerUnitFiber R) :
    (x ⟶ y) ≃ PLift (trials (record x) = trials (record y)) where
  toFun f := ⟨trials_complete.mpr (eq_of_comparison f)⟩
  invFun h := eqToHom (trials_complete.mp h.down)
  left_inv _ := (equivalence R).fullyFaithfulFunctor.map_injective (Subsingleton.elim _ _)
  right_inv _ := Subsingleton.elim _ _

/-- The inverse table map itself preserves changes of coefficients. -/
theorem tables_change (φ : R →+* S) (W : Evaluated R) :
    (finishSingleLedgerUnitBaseChange R φ).obj ((tables R).symm W) =
      (tables S).symm (W.change φ) := by
  apply record_injective
  rw [record_change]
  exact (congrArg (fun Z : Evaluated R => Z.change φ) ((tables R).apply_symm_apply W)).trans
    ((tables S).apply_symm_apply (W.change φ)).symm

/-- Two distinct integer measurements survive as incomparable solutions.
Changing only the idle step to zero leaves the unit fiber. -/
theorem integer_trials :
    (∃ x y : FinishSingleLedgerUnitFiber ℤ, trials (record x) = (1, 1) ∧
      trials (record y) = (1, -1) ∧ IsEmpty (x ⟶ y)) ∧
    ¬ ∃ z : FinishSingleLedgerUnitFiber ℤ, trials (record z) = (0, 1) := by
  obtain ⟨x, hx, _⟩ := (trials_iff (1 : ℤ) 1).mpr ⟨isUnit_one, isUnit_one⟩
  obtain ⟨y, hy, _⟩ := (trials_iff (1 : ℤ) (-1)).mpr ⟨isUnit_one, isUnit_one.neg⟩
  refine ⟨⟨x, y, hx, hy, ⟨fun f => ?_⟩⟩, ?_⟩
  · have h := (trialComparisons x y f).down
    rw [hx, hy] at h
    exact (by decide : (1 : ℤ) ≠ -1) (congrArg Prod.snd h)
  · rintro ⟨z, hz⟩
    have h := ((trials_record z).symm.trans hz)
    exact not_isUnit_zero ((congrArg Prod.fst h) ▸ z.snd.as.property.1)

end SHIGURE.Reconstruction.Phase.FixedLedger
