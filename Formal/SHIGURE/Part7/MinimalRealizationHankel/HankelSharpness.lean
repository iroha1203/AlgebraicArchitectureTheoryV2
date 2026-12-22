import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelShiftRegister
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelUniqueness

/-!
# Sharpness of the uniform word bound in Theorem 23.9

Example 23.11 uses two systems over an arbitrary nonzero commutative
ring. The actual sheaf maps are equal for every typed word of length at
most twice the rank minus two. At the next length one gives zero and
the other gives the identity of the free line.

## Implementation notes

The reachability map has one column for each standard coordinate.
For dual observability we exhibit a retraction of the bounded observation
map, using the reversed order of the word rows.
-/

namespace SHIGURE.MinimalScheme.ShiftRegister

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent

noncomputable section

universe u

/-- The two systems belong to the same family with no additional path Laws. -/
def noLaws (k : Type u) : LinearLawPresentation k Loop where
  Index := PEmpty
  law j := nomatch j

/-- The prescribed total rank of this single-sort system. -/
theorem total_rank (n : ℕ) : (∑ s : Point.{u}, ranks n s) = n + 1 := by
  rw [Fintype.sum_unique]
  rfl

variable (X : Scheme.{u}) (n : ℕ) (cycle : Bool)

/-- The free state sheaf has the required rank on every affine open,
in the universe of the coefficient ring. -/
theorem system_ranks : HasRanks (system X n cycle) (ranks n) := by
  intro s
  change IsFiniteLocallyFreeOfRank (freeModule X (n + 1)) (n + 1)
  refine ⟨freeModule_isFiniteLocallyFree X _, fun U => ?_⟩
  refine ⟨ModuleCat.of Γ(X, U.1) (ULift.{u} (Fin (n + 1)) →₀ Γ(X, U.1)),
    ⟨?_⟩, fun p => ?_⟩
  · exact tildeFinsupp (ULift.{u} (Fin (n + 1))) ≪≫
      (freeModulePullbackIso U.property.fromSpec (n + 1)).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app
        (freeModule X (n + 1))).symm
  · letI : Nontrivial Γ(X, U.1) := p.nontrivial
    simp [Module.rankAtStalk_eq_finrank_of_free]

/-- The column which reaches the specified state coordinate. -/
def basisColumn (s : Point.{u}) (j : Fin (n + 1)) : ShortInputWord Loop s n :=
  ⟨⟨s, iterate s j.val⟩, by rw [iterate_length]; omega⟩

/-- The row which observes the specified state coordinate. -/
def basisRow (s : Point.{u}) (j : Fin (n + 1)) : ShortOutputWord Loop s n :=
  ⟨⟨s, iterate s (n - j.val)⟩, by rw [iterate_length]; omega⟩

/-- The input column of length j is coordinate j. -/
theorem reach_column (s : Point.{u}) (j : Fin (n + 1)) :
    wordColumn X ports (basisColumn n s j) ≫ boundedWordReachMap (system X n cycle) s n =
      insert X j := by
  refine (ι_boundedWordReachMap (system X n cycle) s n (basisColumn n s j)).trans ?_
  change insert X (0 : Fin (n + 1)) ≫ evaluate (system X n cycle) (iterate s j.val) = _
  rw [reach_short X n cycle _ (by rw [iterate_length]; omega)]
  exact congrArg (insert X) (Fin.ext (iterate_length s j.val))

/-- These columns jointly cover the entire state sheaf. -/
theorem reach_epi (s : Point.{u}) :
    Epi (boundedWordReachMap (system X n cycle) s n) := by
  constructor
  intro M f g h
  apply insert_ext X (r := n + 1)
  intro j
  rw [← reach_column X n cycle s j, Category.assoc, Category.assoc, h]

/-- The output row of length n minus j is the j-th coordinate functional. -/
theorem observe_row (s : Point.{u}) (j : Fin (n + 1)) :
    boundedObservationMap (system X n cycle) s n ≫ wordRow X ports (basisRow n s j) =
      read X j := by
  refine (boundedObservationMap_π (system X n cycle) s n (basisRow n s j)).trans ?_
  change evaluate (system X n cycle) (iterate s (n - j.val)) ≫ read X (Fin.last n) = _
  rw [observe_short X n cycle _ (by rw [iterate_length]; omega)]
  apply congrArg (read X)
  apply Fin.ext
  change n - (iterate s (n - j.val)).length = j.val
  rw [iterate_length]
  omega

/-- Adding the observed coordinates in reverse order retracts the short
observation map, over every test scheme. -/
theorem observation_split (s : Point.{u}) :
    ∃ z : boundedOutputModule X Loop ports s n ⟶ freeModule X (n + 1),
      boundedObservationMap (system X n cycle) s n ≫ z = 𝟙 _ := by
  refine ⟨∑ j : Fin (n + 1), wordRow X ports (basisRow n s j) ≫ insert X j, ?_⟩
  rw [Preadditive.comp_sum]
  simp only [← Category.assoc, observe_row]
  apply insert_ext X
  intro j
  change _ = insert X j ≫ 𝟙 (freeModule X (n + 1))
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
  · rw [← Category.assoc, insert_read, if_pos rfl, Category.id_comp]
  · intro l _ h
    rw [← Category.assoc, insert_read, if_neg (Ne.symm h), zero_comp]
  · simp

/-- Both systems satisfy the actual Part 2 minimality predicate. -/
theorem system_minimal : IsMinimal (system X n cycle) := by
  have hp : 0 < ∑ s : Point.{u}, ranks n s := by rw [total_rank]; omega
  apply (isMinimal_iff_bounded _ _ (system_ranks X n cycle) hp).mpr
  rw [total_rank]
  refine ⟨reach_epi X n cycle, fun s => ?_⟩
  obtain ⟨z, hz⟩ := observation_split X n cycle s
  exact epi_of_epi_fac (show dualMap z ≫ dualMap (boundedObservationMap (system X n cycle) s n) =
      𝟙 _ by rw [← dualMap_comp, hz, dualMap_id]; rfl)

variable {k : Type u} [CommRing k]

/-- Each system supplies an object of the category with the stated
positive rank, input and output ports, and no extra Laws. -/
def realization (b : X ⟶ Spec (CommRingCat.of k)) :
    MinimalRealization (noLaws k) ports ports (ranks n) b :=
  ⟨system X n cycle, system_ranks X n cycle,
    (satisfiesLinearLaws_iff_sheaf (noLaws k) b _).mpr (fun j => nomatch j),
    system_minimal X n cycle⟩

/-- The structure module is a retract of the fixed free line. Thus a
zero identity on the line annihilates the unit global section. -/
private theorem unit_eq_zero (h : 𝟙 (freeModule X 1) = 0) : (1 : Γ(X, ⊤)) = 0 := by
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let i : U ⟶ freeModule X 1 := Sigma.ι (fun _ : ULift.{u} (Fin 1) => U) ⟨0⟩
  let p : freeModule X 1 ⟶ U := Sigma.desc (fun _ : ULift.{u} (Fin 1) => 𝟙 U)
  have hip : i ≫ p = 𝟙 U := Sigma.ι_desc _ _
  have hU : 𝟙 U = 0 := by
    rw [← hip, ← Category.id_comp p, h, zero_comp, comp_zero]
  exact congrArg (fun f : U ⟶ U => f.val.app (.op ⊤) (1 : Γ(X, ⊤))) hU

/-- A nonzero coefficient ring detects the difference between zero
and identity on the input and output line. -/
theorem line_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    𝟙 (freeModule (Spec (CommRingCat.of R)) 1) ≠ 0 := by
  intro h
  have he := congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom (unit_eq_zero _ h)
  simp only [map_one, map_zero, one_ne_zero] at he

/-- The separating word precludes an isomorphism between the two objects. -/
theorem not_isomorphic (R : Type u) [CommRing R] [Nontrivial R] :
    let B := Spec (CommRingCat.of R)
    ¬ Nonempty (realization B n false (𝟙 B) ≅ realization B n true (𝟙 B)) := by
  intro B
  let w := iterate (⟨()⟩ : Point.{u}) (2 * n + 1)
  rintro ⟨φ⟩
  have h : publicWord (system B n false) w = publicWord (system B n true) w :=
    φ.hom.hom.publicWord_eq w
  rw [public_last B n false w (iterate_length _ _), public_last B n true w (iterate_length _ _),
    if_neg Bool.false_ne_true, if_pos rfl] at h
  exact line_ne_zero R h.symm

/-- Example 23.11 in the rank convention of the text, including rank one.
Both witnesses are actual minimal objects over the given ring. -/
theorem sharpness (R : Type u) [CommRing R] [Nontrivial R] (N : ℕ) (hN : 0 < N) :
    let B := Spec (CommRingCat.of R)
    ∃ A A' : MinimalRealization (noLaws R) ports ports (fun _ => N) (𝟙 B),
      (∀ {s t} (w : Word Loop s t), w.length ≤ 2 * N - 2 →
        publicWord A.obj w = publicWord A'.obj w ∧
          publicWord A.obj w = if w.length = N - 1 then 𝟙 (freeModule B 1) else 0) ∧
      (∃ w : Word Loop (⟨()⟩ : Point.{u}) ⟨()⟩, w.length = 2 * N - 1 ∧
        publicWord A.obj w = 0 ∧ publicWord A'.obj w = 𝟙 (freeModule B 1)) ∧
      ¬ Nonempty (A ≅ A') := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let B := Spec (CommRingCat.of R)
  refine ⟨realization B m false (𝟙 B), realization B m true (𝟙 B), ?_, ?_, not_isomorphic m R⟩
  · intro s t w hw
    have h : w.length ≤ 2 * m := by omega
    have h₀ := public_short B m false w h
    exact ⟨h₀.trans (public_short B m true w h).symm, h₀⟩
  · let w := iterate (⟨()⟩ : Point.{u}) (2 * m + 1)
    have hw : w.length = 2 * m + 1 := iterate_length _ _
    exact ⟨w, by omega, (public_last B m false w hw).trans (if_neg Bool.false_ne_true),
      (public_last B m true w hw).trans (if_pos rfl)⟩


end

end SHIGURE.MinimalScheme.ShiftRegister
