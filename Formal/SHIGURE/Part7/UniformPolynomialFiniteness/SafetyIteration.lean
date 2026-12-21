import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetySchemes
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyExamples

/-! # Scheme-theoretic iteration and base change

## Implementation notes

Each one-letter inverse image is presented by a pullback square. The intersection
is the greatest lower bound in the subobject order of the original state scheme.
Changing coefficients gives a pullback over the coefficient scheme at every
stage, and the restrictions of the operations commute with this comparison at
the computed stage. Working in the subobject order keeps track of the map
into the original state space, since abstract isomorphism of the source
schemes alone would be insufficient.
-/

namespace SHIGURE.PolynomialDynamics

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {N m q : ℕ}
  (op : Fin m → Fin N → MvPolynomial (Fin N) R)
  (ρ : Fin q → MvPolynomial (Fin N) R)

/-- Theorem 24.4(4). Extending the stage ideal by substitution computes the
inverse image of the closed subscheme along a single operation. -/
theorem stage_preimage (L : ℕ) (j : Fin m) :
    IsPullback (Spec.map (CommRingCat.ofHom
      (quotientChange (pull op j) (wordIdeal op ρ L) _ rfl)))
      (quotientι (Ideal.map (pull op j) (wordIdeal op ρ L))) (stageι op ρ L) (wordMap op [j]) :=
  quotientι_pullback (pull op j) _ _ rfl

/-- Setting 24.1 and Theorem 24.4(4). The next stage represents exactly those
maps to the state scheme that lie in this stage before and after each operation. -/
theorem stage_succ_iff (L : ℕ) {T : Scheme.{u}} (z : T ⟶ stateSpace N R) :
    (∃ t, t ≫ stageι op ρ (L + 1) = z) ↔
      (∃ t, t ≫ stageι op ρ L = z) ∧ ∀ j, ∃ t, t ≫ stageι op ρ L = z ≫ wordMap op [j] := by
  simp only [stage_lift_iff, wordIdeal_succ, sup_le_iff, iSup_le_iff,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker, wordMap_global]

/-- Theorem 24.4(4). In the subobject order the next stage is the intersection
of the current one with all the scheme-theoretic inverse images above. -/
theorem stage_intersection (L : ℕ) :
    IsGLB (insert (Subobject.mk (stageι op ρ L))
      (Set.range fun j => Subobject.mk (quotientι (Ideal.map (pull op j) (wordIdeal op ρ L)))))
      (Subobject.mk (stageι op ρ (L + 1))) := by
  have he (Z : Subobject (stateSpace N R)) :
      Z ≤ Subobject.mk (stageι op ρ (L + 1)) ↔ Z ≤ Subobject.mk (stageι op ρ L) ∧
        ∀ j, Z ≤ Subobject.mk (quotientι (Ideal.map (pull op j) (wordIdeal op ρ L))) := by
    rw [le_stage_iff, le_stage_iff, wordIdeal_succ, sup_le_iff, iSup_le_iff]
    exact and_congr_right fun _ => forall_congr' fun j =>
      (subobject_le_quotient_iff Z (Ideal.map (pull op j) (wordIdeal op ρ L))).symm
  constructor
  · obtain ⟨hL, h⟩ := (he _).mp le_rfl
    rintro Z (rfl | ⟨j, rfl⟩)
    · exact hL
    · exact h j
  · intro Z hZ
    exact (he Z).mpr ⟨hZ (Set.mem_insert _ _),
      fun j => hZ (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩

/-- Structural map of each closed stage to the coefficient scheme. -/
def stageπ (L : ℕ) : stage op ρ L ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (stateBase (wordIdeal op ρ L)))

/-- The structure map is the restriction of the structure map of affine space. -/
theorem stage_over (L : ℕ) :
    stageι op ρ L ≫ Spec.map (CommRingCat.ofHom (C : R →+* MvPolynomial (Fin N) R)) =
      stageπ op ρ L :=
  (Spec.map_comp _ _).symm

variable (φ : R →+* S)

/-- The comparison morphism on the closed stages for any coefficient map. -/
def changeStage (L : ℕ) :
    stage (fun j r => MvPolynomial.map φ (op j r)) (fun i => MvPolynomial.map φ (ρ i)) L ⟶
      stage op ρ L :=
  Spec.map (CommRingCat.ofHom
    (quotientChange (MvPolynomial.map φ) _ _ (map_wordIdeal op ρ φ L)))

/-- Theorem 24.4(3). The new stage is the inverse image in the new state space. -/
theorem stage_state_pullback (L : ℕ) :
    IsPullback (changeStage op ρ φ L)
      (stageι (fun j r => MvPolynomial.map φ (op j r)) (fun i => MvPolynomial.map φ (ρ i)) L)
      (stageι op ρ L) (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ))) :=
  quotientι_pullback _ _ _ (map_wordIdeal op ρ φ L)

/-- Theorem 24.4(3). Each stage, in particular the stationary one, commutes with
base change over the coefficient scheme. The map may be nonflat. -/
theorem stage_base_pullback (L : ℕ) :
    IsPullback (changeStage op ρ φ L)
      (stageπ (fun j r => MvPolynomial.map φ (op j r)) (fun i => MvPolynomial.map φ (ρ i)) L)
      (stageπ op ρ L) (Spec.map (CommRingCat.ofHom φ)) :=
  spec_pullback _ _ _ _ (quotientChange_comp_stateBase _ _ _ (map_wordIdeal op ρ φ L))
    (fun _ _ r s => state_pushout _ _ _ (map_wordIdeal op ρ φ L) r s)

variable {d d₀ : ℕ} (hop : ∀ j r, (op j r).totalDegree ≤ d)
  (hρ : ∀ i, (ρ i).totalDegree ≤ d₀)

include hop hρ

/-- Theorem 24.4(4). The closed subobject, including its embedding, is constant
from the computed bound onwards. -/
theorem stage_stabilizes {L : ℕ} (hL : wordBound N m d d₀ ≤ L) :
    Subobject.mk (stageι op ρ (wordBound N m d d₀)) = Subobject.mk (stageι op ρ L) :=
  congrArg (fun I : Ideal (MvPolynomial (Fin N) R) => Subobject.mk (quotientι I))
    (wordIdeal_stabilizes op ρ hop hρ hL)

/-- The operation on the safety scheme is over the given coefficient scheme. -/
theorem safeMap_base (j : Fin m) :
    safeMap op ρ hop hρ j ≫ stageπ op ρ (wordBound N m d d₀) =
      stageπ op ρ (wordBound N m d d₀) := by
  rw [← stage_over, ← Category.assoc, safeMap_comm, Category.assoc, wordMap_base]

/-- Theorem 24.4(3). With the same bounds after specialization, the new maximal
invariant scheme is the base change of the original one and all the restricted
operations commute with the comparison morphism. -/
theorem safety_base_change :
    let op' := fun j r => MvPolynomial.map φ (op j r)
    let ρ' := fun i => MvPolynomial.map φ (ρ i)
    let B := wordBound N m d d₀
    IsPullback (changeStage op ρ φ B) (stageπ op' ρ' B)
      (stageπ op ρ B) (Spec.map (CommRingCat.ofHom φ)) ∧
      IsGreatest {Z : Subobject (stateSpace N S) | Z ≤ Subobject.mk (stageι op' ρ' 0) ∧
        ∀ j, ∃ u : (Z : Scheme.{u}) ⟶ Z, u ≫ Z.arrow = Z.arrow ≫ wordMap op' [j]}
        (Subobject.mk (stageι op' ρ' B)) ∧
      ∀ j, safeMap op' ρ' (fun k r => (totalDegree_map_le φ (op k r)).trans (hop k r))
        (fun i => (totalDegree_map_le φ (ρ i)).trans (hρ i)) j ≫ changeStage op ρ φ B =
          changeStage op ρ φ B ≫ safeMap op ρ hop hρ j := by
  intro op' ρ' B
  have hop' : ∀ j r, (op' j r).totalDegree ≤ d :=
    fun j r => (totalDegree_map_le φ _).trans (hop j r)
  have hρ' : ∀ i, (ρ' i).totalDegree ≤ d₀ := fun i => (totalDegree_map_le φ _).trans (hρ i)
  refine ⟨stage_base_pullback op ρ φ B, stage_isGreatest op' ρ' hop' hρ', ?_⟩
  intro j
  exact (spec_square _ _ _ _ (quotientChange_comp_quotientPull φ _ _ (map_wordIdeal op ρ φ B)
    op j ((wordIdeal_isLeast op ρ hop hρ).1.2 j) ((wordIdeal_isLeast op' ρ' hop' hρ').1.2 j))).symm

end

namespace SquareZero

noncomputable section

variable (k : Type u) [CommRing k]

/-- Example 24.6. At any stage the safety scheme is the spectrum of the
square-zero test algebra itself. -/
theorem scheme_eq (L : ℕ) :
    stage (operation k) (residual k) L =
      Spec (CommRingCat.of (MvPolynomial (Fin 1) k ⧸ square k)) :=
  congrArg (fun I : Ideal (MvPolynomial (Fin 1) k) =>
    Spec (CommRingCat.of (MvPolynomial (Fin 1) k ⧸ I))) (stage_eq k L)

/-- Example 24.6. For every nonzero base ring the dual number point lifts to
the safety scheme and has no lift to its reduction. -/
theorem epsilon_test [Nontrivial k] (L : ℕ) :
    (∃ t, t ≫ stageι (operation k) (residual k) L = testArrow k (fun _ : Fin 1 => epsilon k)) ∧
    ¬ ∃ t, t ≫ quotientι (square k).radical = testArrow k (fun _ : Fin 1 => epsilon k) := by
  refine ⟨(stage_test_iff _ _ L _).mpr (fun i w _ => epsilon_safe k i w), ?_⟩
  exact fun h => epsilon_lost k ((quotientι_test_iff _ _).mp h)

/-- Example 24.6, with the base allowed to be an arbitrary commutative ring.
The radical is the coordinate ideal and the reduction loses the dual-number
point jointly exactly over the nonzero reduced bases. Field-valued points
agree independently of the base. -/
theorem scheme_example_iff (L : ℕ) :
    ((square k).radical = linear k ∧
      (∀ (F : Type u) [Field F] [Algebra k F] (x : Fin 1 → F),
        (∃ t, t ≫ quotientι (square k).radical = testArrow k x) ↔
          ∃ t, t ≫ quotientι (square k) = testArrow k x) ∧
      (∃ t, t ≫ stageι (operation k) (residual k) L = testArrow k (fun _ : Fin 1 => epsilon k)) ∧
      ¬ ∃ t, t ≫ quotientι (square k).radical = testArrow k (fun _ : Fin 1 => epsilon k)) ↔
      IsReduced k ∧ Nontrivial k := by
  constructor
  · rintro ⟨hr, _, _, h⟩
    refine ⟨(radical_eq_iff k).mp hr, ?_⟩
    rcases subsingleton_or_nontrivial k with ht | hn
    · letI : Subsingleton k := ht
      letI : Subsingleton (MvPolynomial (Fin 1) k ⧸ square k) :=
        (algebraMap k _).codomain_trivial
      exact False.elim (h ((quotientι_test_iff _ _).mpr
        fun _ _ => RingHom.mem_ker.mpr (Subsingleton.elim _ _)))
    · exact hn
  · rintro ⟨hr, hn⟩
    exact ⟨(radical_eq_iff k).mpr hr,
      fun _ _ _ x => quotientι_radical_test_iff (square k) (aeval x).toRingHom,
      epsilon_test k L⟩

/-- Example 24.6 over an arbitrary field. The closed subscheme defined by the
radical is the origin. It agrees on all field-valued points and loses the
displayed point of the safety scheme over the dual numbers. -/
theorem field_scheme_example (K : Type u) [Field K] (L : ℕ) :
    (square K).radical = linear K ∧
    (∀ (F : Type u) [Field F] [Algebra K F] (x : Fin 1 → F),
      (∃ t, t ≫ quotientι (square K).radical = testArrow K x) ↔
        ∃ t, t ≫ quotientι (square K) = testArrow K x) ∧
    (∃ t, t ≫ stageι (operation K) (residual K) L = testArrow K (fun _ : Fin 1 => epsilon K)) ∧
    ¬ ∃ t, t ≫ quotientι (square K).radical = testArrow K (fun _ : Fin 1 => epsilon K) :=
  (scheme_example_iff K L).mpr ⟨inferInstance, inferInstance⟩

end

end SquareZero

end SHIGURE.PolynomialDynamics
