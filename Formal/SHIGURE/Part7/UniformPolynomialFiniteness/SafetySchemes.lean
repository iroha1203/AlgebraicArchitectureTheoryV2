import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyAffine

/-! # The maximal invariant closed subscheme

## Implementation notes

The objects and arrows in this file live in the category of schemes. Invariance
is exhibited by an endomorphism commuting with the closed immersion. Maximality
is proved for all schemes mapping into the state space and equipped with lifts
of the operations. In particular it holds for every invariant closed subscheme.
Recording the endomorphisms themselves retains the action on nilpotent test
points, which the induced maps of topological spaces would forget.
-/

namespace SHIGURE.PolynomialDynamics

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {N m q : ℕ}
  (op : Fin m → Fin N → MvPolynomial (Fin N) R)
  (ρ : Fin q → MvPolynomial (Fin N) R)

/-- The affine state space of Setting 24.1. -/
def stateSpace (N : ℕ) (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial (Fin N) R))

/-- The operation determined by a word as a morphism of affine schemes. -/
def wordMap (w : List (Fin m)) : stateSpace N R ⟶ stateSpace N R :=
  Spec.map (CommRingCat.ofHom (wordPull op w))

/-- The empty word acts by the identity morphism. -/
theorem wordMap_nil : wordMap op [] = 𝟙 (stateSpace N R) :=
  Spec.map_id _

/-- Concatenation acts by composition in the order of Setting 24.1. -/
theorem wordMap_append (v w : List (Fin m)) :
    wordMap op (v ++ w) = wordMap op w ≫ wordMap op v := by
  have e : wordPull op (v ++ w) = (wordPull op w).comp (wordPull op v) :=
    RingHom.ext (wordPull_append op v w)
  rw [wordMap, e, CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

/-- Every word morphism fixes the coefficient scheme. -/
theorem wordMap_base (w : List (Fin m)) :
    wordMap op w ≫ Spec.map (CommRingCat.ofHom (C : R →+* MvPolynomial (Fin N) R)) =
      Spec.map (CommRingCat.ofHom C) := by
  have h (r : R) : wordPull op w (C r) = C r := by
    induction w with
    | nil => rfl
    | cons j w ih => rw [wordPull_cons, pull_C, ih]
  rw [wordMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

/-- The morphism of a one-letter word acts on global functions by substitution. -/
theorem wordMap_global (j : Fin m) {T : Scheme.{u}} (z : T ⟶ stateSpace N R) :
    (specGlobalHom (z ≫ wordMap op [j])).hom = (specGlobalHom z).hom.comp (pull op j) := by
  rw [wordMap, specGlobalHom_postcomp]
  rfl

/-- The morphism of affine schemes specified by a tuple in a test algebra. -/
def testArrow (R : Type u) [CommRing R] [Algebra R S] (x : Fin N → S) :
    Spec (CommRingCat.of S) ⟶ stateSpace N R :=
  Spec.map (CommRingCat.ofHom (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).toRingHom)

/-- The action on tuples agrees with the action on morphisms from the test scheme. -/
theorem testArrow_word [Algebra R S] (x : Fin N → S) (w : List (Fin m)) :
    testArrow R x ≫ wordMap op w = testArrow R (wordAction op w x) := by
  rw [testArrow, wordMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (aeval_wordPull op w x)))

/-- Setting 24.1. The actual scheme `W_L` with the entire bounded equation ideal. -/
def stage (L : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial (Fin N) R ⧸ wordIdeal op ρ L))

/-- The inclusion of `W_L` in the state space. -/
def stageι (L : ℕ) : stage op ρ L ⟶ stateSpace N R :=
  quotientι (wordIdeal op ρ L)

/-- Setting 24.1. Each stage is a closed subscheme of the original state space. -/
instance stageι_closed (L : ℕ) : IsClosedImmersion (stageι op ρ L) :=
  quotientι_closed _

/-- The entire defining ideal detects factorization of arbitrary scheme morphisms. -/
theorem stage_lift_iff (L : ℕ) {T : Scheme.{u}} (z : T ⟶ stateSpace N R) :
    (∃ t, t ≫ stageι op ρ L = z) ↔ wordIdeal op ρ L ≤ RingHom.ker (specGlobalHom z).hom :=
  quotientι_lift_iff _ z

/-- A subobject is contained in a stage precisely when it satisfies the stage equations. -/
theorem le_stage_iff (L : ℕ) (Z : Subobject (stateSpace N R)) :
    Z ≤ Subobject.mk (stageι op ρ L) ↔
      wordIdeal op ρ L ≤ RingHom.ker (specGlobalHom Z.arrow).hom :=
  subobject_le_quotient_iff Z _

/-- On test algebras the bounded residual test detects factorization through `W_L`. -/
theorem stage_test_iff [Algebra R S] (L : ℕ) (x : Fin N → S) :
    (∃ t, t ≫ stageι op ρ L = testArrow R x) ↔
      ∀ i w, List.length w ≤ L → aeval (wordAction op w x) (ρ i) = 0 :=
  (quotientι_test_iff (wordIdeal op ρ L) (aeval x).toRingHom).trans
    (wordIdeal_le_eval_iff op ρ L x)

/-- The stage inclusions are nested, with unique transition morphisms. -/
theorem stage_nested {K L : ℕ} (h : K ≤ L) : ∃! t, t ≫ stageι op ρ K = stageι op ρ L := by
  have he : Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (wordIdeal_mono op ρ h))) ≫
      stageι op ρ K = stageι op ρ L := by
    rw [stageι, quotientι, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Ideal.Quotient.factor_comp_mk]
    rfl
  exact ⟨_, he, fun t ht => (cancel_mono (stageι op ρ K)).mp (ht.trans he.symm)⟩

variable {d d₀ : ℕ} (hop : ∀ j r, (op j r).totalDegree ≤ d)
  (hρ : ∀ i, (ρ i).totalDegree ≤ d₀)

/-- Theorem 24.4(2). The restriction of an operation to the computed stage. -/
def safeMap (j : Fin m) :
    stage op ρ (wordBound N m d d₀) ⟶ stage op ρ (wordBound N m d d₀) :=
  Spec.map (CommRingCat.ofHom
    (quotientPull op _ j ((wordIdeal_isLeast op ρ hop hρ).1.2 j)).toRingHom)

include hop hρ

/-- The restricted operation commutes with the inclusion of the safety scheme. -/
theorem safeMap_comm (j : Fin m) :
    safeMap op ρ hop hρ j ≫ stageι op ρ (wordBound N m d d₀) =
      stageι op ρ (wordBound N m d d₀) ≫ wordMap op [j] :=
  spec_square _ _ _ _ (quotientPull_comp_mk op _ j ((wordIdeal_isLeast op ρ hop hρ).1.2 j))

/-- Theorem 24.4(1–2). The computed closed subscheme represents all safe test points. -/
theorem stage_safe_iff [Algebra R S] (x : Fin N → S) :
    (∃ t, t ≫ stageι op ρ (wordBound N m d d₀) = testArrow R x) ↔
      ∀ i w, aeval (wordAction op w x) (ρ i) = 0 :=
  (stage_test_iff op ρ _ x).trans (finite_test_iff op ρ hop hρ x)

/-- Theorem 24.4(2). The computed stage lies in the initial zero locus, carries
all the restricted operations, and every invariant scheme in that locus factors
through it uniquely. In particular this characterizes the largest invariant
closed subscheme, with no reducedness hypothesis on the competing scheme. -/
theorem maximal_invariant :
    let ι := stageι op ρ (wordBound N m d d₀)
    IsClosedImmersion ι ∧ (∃! t, t ≫ stageι op ρ 0 = ι) ∧
      (∀ j, safeMap op ρ hop hρ j ≫ ι = ι ≫ wordMap op [j]) ∧
      ∀ (Z : Scheme.{u}) (z : Z ⟶ stateSpace N R), (∃ t, t ≫ stageι op ρ 0 = z) →
        (∀ j, ∃ u : Z ⟶ Z, u ≫ z = z ≫ wordMap op [j]) → ∃! t, t ≫ ι = z := by
  intro ι
  refine ⟨stageι_closed _ _ _, stage_nested op ρ (Nat.zero_le _), safeMap_comm op ρ hop hρ, ?_⟩
  intro Z z h₀ h
  have hI : wordIdeal op ρ 0 ≤ RingHom.ker (specGlobalHom z).hom :=
    (stage_lift_iff op ρ 0 z).mp h₀
  have hs (j : Fin m) : Ideal.map (pull op j) (RingHom.ker (specGlobalHom z).hom) ≤
      RingHom.ker (specGlobalHom z).hom := by
    obtain ⟨u, hu⟩ := h j
    exact map_ker_le_of_lift z (pull op j) u hu
  obtain ⟨t, ht⟩ := (stage_lift_iff op ρ _ z).mpr ((wordIdeal_isLeast op ρ hop hρ).2 ⟨hI, hs⟩)
  exact ⟨t, ht, fun t' ht' => (cancel_mono ι).mp (ht'.trans ht.symm)⟩

/-- Theorem 24.4(2) in the subobject order. The closed stage is greatest even
among arbitrary invariant subobjects of the initial zero locus. -/
theorem stage_isGreatest :
    IsGreatest {Z : Subobject (stateSpace N R) | Z ≤ Subobject.mk (stageι op ρ 0) ∧
      ∀ j, ∃ u : (Z : Scheme.{u}) ⟶ Z, u ≫ Z.arrow = Z.arrow ≫ wordMap op [j]}
      (Subobject.mk (stageι op ρ (wordBound N m d d₀))) := by
  obtain ⟨_, h₀, hs, hm⟩ := maximal_invariant op ρ hop hρ
  refine ⟨⟨Subobject.mk_le_mk_of_comm _ h₀.exists.choose_spec, ?_⟩, ?_⟩
  · intro j
    let ι := stageι op ρ (wordBound N m d d₀)
    refine ⟨(Subobject.underlyingIso ι).hom ≫ safeMap op ρ hop hρ j ≫
      (Subobject.underlyingIso ι).inv, ?_⟩
    rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow, hs,
      ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  · rintro Z ⟨hz, hu⟩
    obtain ⟨t, ht, _⟩ := hm _ Z.arrow ⟨_, Subobject.ofLEMk_comp hz⟩ hu
    exact Subobject.le_mk_of_comm t ht

end

end SHIGURE.PolynomialDynamics
