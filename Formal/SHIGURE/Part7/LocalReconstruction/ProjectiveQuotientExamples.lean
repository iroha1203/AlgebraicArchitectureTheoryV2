import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientBoundGluing
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafExamples

/-! # Why the full ambient operation must be retained on nonfree carriers

## Implementation notes

Use the first direct summand over a product ring from the module-sheaf
tests. This module is finite projective and admits no global frame over
a nontrivial base. Cut its zero section out by all linear forms. The
identity and zero operations give distinct ambient graph tables, with the
same restriction and hence the same glued map of quotient algebras.

For the degree distinction in Theorem 22.2a(3), substitute `m(1) X` for
each linear form `m`. The inclusion of the first summand into the product
then gives the coefficient `(1, 0)`. This test avoids choosing a global
frame and detects the degree even when the coefficient is a zero divisor.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation.Examples

open CategoryTheory CoefficientDescent ModuleSheaf SymmetricAlgebra

noncomputable section

variable (R : Type u) [CommRing R]

/-- The origin in the finite projective first summand of the two-component ring. -/
def origin : Presentation (R × R) where
  ambient := firstFactor R
  finite := (finiteLocallyFree_iff_finite_projective.mp (firstFactor_finite R)).1
  projective := (finiteLocallyFree_iff_finite_projective.mp (firstFactor_finite R)).2
  ideal := Ideal.span (Set.range (ι (R × R) (Module.Dual (R × R) (firstFactor R))))

/-- Exactly the zero assignment passes the equations on all tests. -/
theorem holds {S : Type u} [CommRing S] [Algebra (R × R) S] (x : (origin R).Tuple S) :
    (origin R).Holds x ↔ x = 0 := by
  rw [Presentation.holds_iff]
  change Ideal.span (Set.range (ι (R × R) (Module.Dual (R × R) (origin R).ambient))) ≤
    RingHom.ker (SymmetricAlgebra.lift x) ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h
    apply LinearMap.ext
    intro l
    exact (lift_ι_apply x l).symm.trans (h ⟨l, rfl⟩)
  · rintro rfl _ ⟨l, rfl⟩
    exact lift_ι_apply (0 : (origin R).Tuple S) l

/-- Every actual tensor in the solution functor is zero. -/
theorem tensor_zero {S : Type u} [CommRing S] [Algebra (R × R) S] (x : (origin R).Point S) :
    (origin R).tensor x = 0 := by
  apply ((origin R).pair S).injective
  rw [Presentation.pair_tensor, map_zero]
  exact (holds R x.val).mp x.property

/-- Each linear operation fixes the origin, so its finite table gives a
valid retained ambient record with identity restriction. -/
def retain (k : (origin R).ambient ⟶ (origin R).ambient) : Ambient (origin R) (origin R) where
  operation := (ProjectiveTests.LinearGraph.read k).graph
  restricted := Graph.identity _
  factor A x := by
    rw [Graph.app_identity, ProjectiveTests.LinearGraph.read_app, tensor_zero, map_zero]

/-- Distinct ambient operations can have identical quotient tests at all algebras. -/
theorem distinct [Nontrivial R] :
    retain R 0 ≠ retain R (𝟙 _) ∧
      (retain R 0).restricted = (retain R (𝟙 _)).restricted := by
  refine ⟨fun h => ?_, rfl⟩
  have e : (0 : (origin R).ambient ⟶ (origin R).ambient) = 𝟙 _ := by
    apply (ProjectiveTests.LinearGraph.equiv _ _).injective
    exact ProjectiveTests.LinearGraph.ext (congrArg Ambient.operation h)
  have a : 0 = (1 : R) :=
    congrArg (fun k : (origin R).ambient ⟶ (origin R).ambient => (k.hom (1 : R) : R)) e
  exact zero_ne_one a

open MvPolynomial in
/-- In the degree test of Theorem 22.2a(3), substituting `m(x) X` for each
linear form `m` detects any form that takes a nonzero value at `x`. -/
private theorem linear_not_bounded_zero {S : Type u} [CommRing S] {P : Presentation S}
    (l : Module.Dual S P.ambient) (x : P.ambient) (h : l x ≠ 0) :
    ι S _ l ∉ P.bounded 0 := by
  letI := nontrivial_of_ne _ _ h
  let f := (Module.Dual.eval S P.ambient x).smulRight (X (0 : Fin 1) : MvPolynomial (Fin 1) S)
  have hf (m : Module.Dual S P.ambient) :
      (SymmetricAlgebra.lift f (ι S _ m)).totalDegree ≤ 1 := by
    rw [lift_ι_apply]
    exact (totalDegree_smul_le (m x) _).trans (totalDegree_X _).le
  intro hd
  have he := hd S 1 (SymmetricAlgebra.lift f) hf
  rw [lift_ι_apply, show f l = l x • (X (0 : Fin 1) : MvPolynomial (Fin 1) S) from rfl,
    smul_eq_C_mul, C_mul_X_eq_monomial, totalDegree_monomial _ h,
    Finsupp.sum_single_index (by rfl)] at he
  exact Nat.not_succ_le_zero 0 he

/-- Theorem 22.2a(3) on a nonfree carrier. Every restricted coordinate
admits the zero representative, while the retained identity has exact
degree one because the first idempotent is nonzero over a nontrivial ring. -/
theorem retain_identity_bounds [Nontrivial R] :
    (retain R (𝟙 _)).restricted.HasBound 0 ∧
      ¬ (retain R (𝟙 _)).HasBound 0 ∧ (retain R (𝟙 _)).HasBound 1 := by
  have pull_form (l : Module.Dual (R × R) (origin R).ambient) :
      ambientPull (origin R) (origin R) (retain R (𝟙 _)).operation (ι (R × R) _ l) =
        ι (R × R) _ l := by
    change ambientPull (origin R) (origin R)
      (ProjectiveTests.LinearGraph.read (𝟙 _)).graph (ι (R × R) _ l) = _
    rw [ambientPull_linear, symmetricMap_ι]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · apply (Graph.hasBound_iff _ _).mpr
    intro l
    refine ⟨0, ?_, Submodule.zero_mem _⟩
    intro A x
    change SymmetricAlgebra.lift x.val 0 = ((Graph.identity _).app A x).val l
    rw [map_zero, Graph.app_identity, (holds R x.val).mp x.property]
    rfl
  · intro h
    let i : Module.Dual (R × R) (origin R).ambient :=
      { toFun := fun x => (x, 0)
        map_add' := fun _ _ => Prod.ext rfl (zero_add (0 : R)).symm
        map_smul' := fun a _ => Prod.ext rfl (mul_zero a.2).symm }
    have hi := h i
    rw [pull_form] at hi
    exact linear_not_bounded_zero (P := origin R) i (1 : R)
      (fun e => one_ne_zero (congrArg Prod.fst e : (1 : R) = 0)) hi
  · intro l
    rw [pull_form]
    intro S _ _ n e he
    exact he l

/-- On every simultaneous free cover the quotient has a constant
representative on each open. Some coordinate of the retained operation
still has degree exactly one on at least one of these opens. -/
theorem retain_identity_charts [Nontrivial R] (C : Cover (origin R) (origin R)) :
    (∀ i, (C.read (retain R (𝟙 _)).restricted i).HasBound 0) ∧
      ∃ i : C.opens, ∃ j, (((C.input i).retained (C.output i)
        ((retain R (𝟙 _)).change (Localization.Away i.val))).operation.polynomial j).totalDegree =
          1 := by
  obtain ⟨restricted, positive, le⟩ := retain_identity_bounds R
  refine ⟨(C.hasBound_iff _ _).mp restricted, ?_⟩
  by_contra! h
  apply positive
  apply (C.retained_bound_iff _ _).mpr
  intro i j
  exact Nat.le_of_lt_succ (lt_of_le_of_ne ((C.retained_bound_iff _ _).mp le i j) (h i j))

/-- These charts cannot be replaced by one frame on the whole module. -/
theorem no_frame [Nontrivial R] : IsEmpty (Frame (origin R)) :=
  ⟨fun b => firstFactor_notFree R (Module.Free.of_basis b.basis)⟩

/-- Every independent free covering realizes the same quotient morphism
for the identity and zero ambient maps. -/
theorem coincident (C : Cover (origin R) (origin R)) :
    C.sheafEquiv (C.equiv (retain R 0).restricted) =
      C.sheafEquiv (C.equiv (retain R (𝟙 _)).restricted) := rfl

/-- There is a finite free cover on which each compatible family determines
exactly one map of quotient algebra sheaves. For an arbitrary cover the
corresponding uniqueness and existence statement is `Cover.glue`. -/
theorem genuine_gluing [Nontrivial R] :
    IsEmpty (Frame (origin R)) ∧ ∃ C : Cover (origin R) (origin R),
      ∀ L : C.Family, C.Compatible L →
        ∃! φ : (origin R).algebra ⟶ (origin R).algebra,
          ∀ i : C.opens, Affine.localMap (R × R) φ i.val = C.maps L i := by
  obtain ⟨C⟩ := Cover.exists (origin R) (origin R)
  exact ⟨no_frame R, C, C.glue⟩

end

end SHIGURE.Reconstruction.ProjectiveEquation.Examples
