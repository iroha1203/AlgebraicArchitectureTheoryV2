import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulBottom

/-!
# Positive-degree exactness of the Koszul complex (Lemma C.3)

Implementation notes. For a cycle (x,y) in the cone, lift y first, then
correct x by a multiple of that lift. In degree one the existence of the
first lift is precisely where regularity on the preceding quotient enters.
-/

namespace SHIGURE.Koszul
open CategoryTheory RingTheory.Sequence
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}

namespace Chain

/-- In C.3 the next scalar has to act injectively only on degree-zero
homology. Positive degrees use exactness of the preceding complex. -/
theorem cone_exact (K : Chain M) (r : R)
    (he : ∀ n, Function.Exact (K.d (n+1)) (K.d n))
    (hr : ∀ y, r • y ∈ LinearMap.range (K.d 0) → y ∈ LinearMap.range (K.d 0))
    (n : ℕ) : Function.Exact ((K.cone r).d (n+1)) ((K.cone r).d n) := by
  rintro ⟨x, y⟩
  change K.coneD r n (x, y) = 0 ↔ (x, y) ∈ Set.range (K.coneD r (n+1))
  constructor
  · intro h
    have hyx : K.d n x + r • y = 0 ∧ y ∈ LinearMap.range (K.d n) := by
      cases n with
      | zero =>
        rw [coneD_zero] at h
        refine ⟨h, hr _ ⟨-x, ?_⟩⟩
        rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]
      | succ n =>
        rw [coneD_succ] at h
        exact ⟨congrArg Prod.fst h, (he n y).mp (neg_eq_zero.mp (congrArg Prod.snd h))⟩
    obtain ⟨a, ha⟩ := hyx.2
    obtain ⟨b, hb⟩ := (he n (x + r • a)).mp (by rw [map_add, map_smul, ha, hyx.1])
    refine ⟨(b, -a), ?_⟩
    rw [coneD_succ, hb, smul_neg, add_neg_cancel_right, map_neg, neg_neg, ha]
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact K.coneD_sq r n z

end Chain

variable (M)

/-- The full induction of Lemma C.3. No properness assumption on the
ideal is needed, including in the case of a unit in the sequence. -/
theorem exact_positive (rs : List R) (h : IsWeaklyRegular M rs) (n : ℕ) :
    Function.Exact ((koszul M rs).d (n+1)) ((koszul M rs).d n) := by
  induction rs using List.reverseRecOn generalizing n with
  | nil =>
    intro x
    exact ⟨fun _ => ⟨PUnit.unit, @Subsingleton.elim PUnit _ _ _⟩, fun _ => rfl⟩
  | append_singleton rs r ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
    rw [koszul_append]
    apply Chain.cone_exact _ r (ih h.1)
    intro y hy
    apply (bottom_exact M rs y).mp
    apply h.2
    dsimp only
    rw [smul_zero, ← map_smul]
    exact (bottom_exact M rs _).mpr hy

/-- Exactness in the mathlib chain complex of C.3. -/
theorem exactAt_succ (rs : List R) (h : IsWeaklyRegular M rs) (n : ℕ) :
    (koszul M rs).complex.ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
  simp only [Chain.complex_d]
  exact exact_positive M rs h n

end SHIGURE.Koszul
