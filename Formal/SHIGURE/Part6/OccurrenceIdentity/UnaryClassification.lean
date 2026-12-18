import Formal.SHIGURE.Part6.OccurrenceIdentity.UnarySpecialization
import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextCongruence

/-! # Theorems 17.6 and 9.5 for unary systems

## Implementation notes

There is one variable sort. Its setoid determines the whole family in
Definition 17.4. Using the inherited order on these setoids retains every
inclusion and hence every factor arrow of Definition 9.4.
-/

namespace SHIGURE.Occurrence.Unary

open QuotientsSymmetry CategoryTheory

universe u

variable {E O : Type u} (A : UnarySystem E O) (R : A.State → A.State → Prop)

/-- Theorem 17.6 specializes to membership in the interval (9.3). -/
theorem sound_iff_mem_interval (θ : OperationCongruence A) :
    (data A R).vocabulary.Sound (data A R).system (fun _ => θ.toSetoid) ↔
      θ ∈ Set.Icc (generated A R) (observationCongruence A) := by
  rw [(data A R).sound_iff_bounds]
  simp only [closure_eq, agreement_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨fun {x y} => (h PUnit.unit x y).1, fun {x y} => (h PUnit.unit x y).2⟩
  · rintro ⟨h, k⟩
    exact ⟨(functional_iff A R _).mpr θ.stable, fun _ _ _ => ⟨fun a => h a, fun a => k a⟩⟩

/-- Sound setoids on the sole state sort, ordered by inclusion as in §17.2. -/
abbrev SoundSetoids :=
  { θ : Setoid A.State // (data A R).vocabulary.Sound (data A R).system (fun _ => θ) }

/-- Recover the operation law for every sound setoid from Definition 17.4,
then place the resulting congruence in (9.3) by Theorem 17.6. -/
def toInterval (θ : SoundSetoids A R) : RepairInterval A R :=
  let φ : OperationCongruence A := ⟨θ.val, (functional_iff A R _).mp θ.property.1.2.1⟩
  ⟨φ, (sound_iff_mem_interval A R φ).mp θ.property⟩

/-- The inclusion order in Theorem 17.6 agrees exactly with that in Theorem 9.5. -/
def intervalOrderIso : RepairInterval A R ≃o SoundSetoids A R where
  toFun θ := ⟨θ.val.toSetoid, (sound_iff_mem_interval A R θ.val).mpr θ.property⟩
  invFun := toInterval A R
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Theorem 9.5 recovered from the unary case of §17.2, including all comparisons. -/
noncomputable def classification : QuotientRepair A R ≌ SoundSetoids A R :=
  (quotientRepairEquivalence A R).trans (intervalOrderIso A R).equivalence

/-- The classification sends an actual quotient map to its kernel on occurrences. -/
theorem classification_obj (Q : QuotientRepair A R) :
    ((classification A R).functor.obj Q).val = Setoid.ker Q.q.toFun := rfl

/-- Theorem 17.6 also yields the existence part of Theorem 9.5 for arbitrary
requests, including on empty state sets. -/
theorem exists_sound_iff_quotientRepair :
    (∃ θ, (data A R).vocabulary.Sound (data A R).system θ) ↔
      Nonempty (QuotientRepair A R) := by
  rw [(data A R).exists_sound_iff, quotientRepair_nonempty_iff_bounds]
  exact ⟨fun h s {x y} => h s x y, fun h s _ _ a => h s a⟩

end SHIGURE.Occurrence.Unary
