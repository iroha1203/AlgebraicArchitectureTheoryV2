import Formal.SHIGURE.Part6.RepairObservation.Linear.Section
import Formal.SHIGURE.Part6.RepairObservation.Linear.Questions

/-! # One linear section for all observation fibers of Theorem 21.4

## Implementation notes

A section is fixed before the known data or the observation is supplied.
The output is a function on the image of the observation, as prescribed
by (21.4). The uniqueness in Theorem 20.4 applies to the output selected
by this section. Different sections can give different valid decoders.
On a fiber consisting of insoluble inputs the right hand sides themselves
can vary, but the output is always the same failure symbol.
-/

namespace SHIGURE.Correction

open Query Query.Decision

section Factor
variable {R V H Y U A : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)
  (σ : E.D.range →ₗ[R] H) (input : U → V) (o : U → A)

/-- Whenever a numerical reply exists, the output computed using any
single choice on the image is constant on observation fibers. -/
theorem sufficient_sectionOutput
    (h : Selects o (fun x => E.Valid (input x))) :
    Sufficient o (fun x => sectionOutput E.D σ (E.rhs (input x))) := by
  intro x y e
  by_cases hx : E.Solvable (input x)
  · exact congrArg (sectionOutput E.D σ) ((E.numerical_iff input o).mp h x y e hx)
  · have he := (E.decision_iff input o).mp (E.decision_of_numerical input o h) e
    have hy : ¬ E.Solvable (input y) := fun p => hx (Eq.mpr he p)
    exact ((sectionOutput_eq_none_iff E.D σ _).mpr hx).trans
      ((sectionOutput_eq_none_iff E.D σ _).mpr hy).symm

/-- Theorem 21.4 combined with Theorem 20.4. A common numerical
selection exists exactly when this one fixed linear section gives a
unique decoder with the prescribed values on the actual image. -/
theorem numerical_iff_section_decoder (split : E.D.rangeRestrict.comp σ = LinearMap.id) :
    Selects o (fun x => E.Valid (input x)) ↔
      ∃! g : Set.range o → Option H, ∀ x,
        g (Set.rangeFactorization o x) = sectionOutput E.D σ (E.rhs (input x)) ∧
        E.Valid (input x) (g (Set.rangeFactorization o x)) := by
  constructor
  · intro h
    obtain ⟨g, hg, unique⟩ :=
      (factor_iff _ _).mpr (E.sufficient_sectionOutput σ input o h)
    refine ⟨g, fun x => ⟨(congrFun hg x).symm, ?_⟩, ?_⟩
    · rw [show g (Set.rangeFactorization o x) = _ from (congrFun hg x).symm]
      exact E.valid_sectionOutput σ split (input x)
    · exact fun f hf => unique f (funext fun x => (hf x).1.symm)
  · rintro ⟨g, hg, -⟩
    exact ⟨g, fun x => (hg x).2⟩

end Factor

variable {k V H Y : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y] (E : Correction k V H Y)

/-- Theorem 21.4, last sentence of the proof. One section works
simultaneously for every known linear datum, every value of that datum
and every subset of any scalar menu satisfying the numerical inclusion.
There is no dimension or finiteness hypothesis. -/
theorem exists_uniform_section :
    ∃ σ : E.D.range →ₗ[k] H, E.D.rangeRestrict.comp σ = LinearMap.id ∧
      ∀ (I : Type*) [AddCommGroup I] [Module k I] (L : V →ₗ[k] I) (s : I)
        (J : Type*) (q : J → V →ₗ[k] k) (t : Set J),
        L.ker ⊓ (measurement q t).ker ≤ E.B.ker →
        let o := observe (ask {v | L v = s} q) t
        ∃! g : Set.range o → Option H, ∀ x,
          g (Set.rangeFactorization o x) = sectionOutput E.D σ (E.rhs x.val) ∧
          E.Valid x.val (g (Set.rangeFactorization o x)) := by
  refine ⟨imageSection E.D, rangeRestrict_comp_imageSection E.D, ?_⟩
  intro I _ _ L s J q t h o
  exact (E.numerical_iff_section_decoder _ Subtype.val o
    (rangeRestrict_comp_imageSection E.D)).mp (E.numerical_upper (known L s) (measurement q t) h)

end SHIGURE.Correction
