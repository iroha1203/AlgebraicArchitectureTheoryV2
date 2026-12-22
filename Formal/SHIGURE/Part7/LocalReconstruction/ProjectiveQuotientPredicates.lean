import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientBounds

/-! # Testing projective equation graphs on the integral line

## Implementation notes

Use one line, a second presentation with equation twice the coordinate
equal to zero, and the coordinate in a one-element frame. The ideal on
the line is zero, so no representative can lower its degree. This also
allows testing the full graph and the retained polynomial against the
same degree bounds. The vanishing and identity operations supply two
distinct tables on that very line.
-/

namespace SHIGURE.Reconstruction.ProjectiveEquation.Test

open CategoryTheory MvPolynomial SymmetricAlgebra

noncomputable section

/-- The finite projective integral line with no equations imposed. -/
def line : Presentation ℤ := { Presentation.twice with ideal := ⊥ }

/-- Use the scalar basis only to read the degree of a single test coordinate. -/
def frame : Frame line := ⟨1, Module.Basis.singleton (Fin 1) ℤ⟩

/-- The dual basis form of the line. -/
def linear : Module.Dual ℤ line.ambient := frame.basis.dualBasis (0 : Fin 1)

/-- Its symmetric algebra generator. -/
def variableX : Sym ℤ line.ambient := ι ℤ _ linear

/-- The chosen generator is already detected in the first free chart. -/
theorem variable_degree : (frame.ambient variableX).totalDegree = 1 := by
  rw [variableX, linear, frame.ambient_basis, totalDegree_X]

/-- The ideal of the line does not identify distinct representatives. -/
theorem class_injective : Function.Injective line.classOf := by
  intro p q h
  exact sub_eq_zero.mp (show p - q = 0 from (line.classOf_eq p q).mp h)

/-- Both outcomes of the membership table on the same scalar assignment. -/
theorem domain_tests :
    let x : line.Tuple ℤ := Module.Dual.eval ℤ ℤ 1
    (Domain.read line).membership.value ⟨CommAlgCat.of ℤ ℤ, x⟩ ∧
    ¬ (Domain.read Presentation.twice).membership.value ⟨CommAlgCat.of ℤ ℤ, x⟩ := by
  intro x
  refine ⟨?_, Presentation.twice_membership.1⟩
  exact (line.holds_iff x).mpr bot_le

/-- The identity substitution can target the full line but fails the second equation. -/
theorem admissible_tests :
    Admissible line line (AlgHom.id ℤ _) ∧
    ¬ Admissible line Presentation.twice (AlgHom.id ℤ _) := by
  refine ⟨bot_le, fun h => ?_⟩
  apply Presentation.twice_membership.1
  intro p hp
  have he : p = 0 := h hp
  rw [he, map_zero]

/-- The actual graph has a positive and a rejected coordinate representative. -/
theorem representative_tests :
    (Graph.identity line).Represents linear variableX ∧
    ¬ (Graph.identity line).Represents linear 0 := by
  rw [Graph.represents_iff, Graph.represents_iff, Graph.pull_identity]
  refine ⟨rfl, fun h => ?_⟩
  have hx : 0 = variableX := class_injective h
  have hd := variable_degree
  rw [← hx, map_zero, totalDegree_zero] at hd
  exact Nat.zero_ne_one hd

/-- Simultaneous tests at the universal point and at the integral unit.
A false answer at the unit cannot coexist with the given universal reading. -/
theorem naturality_tests :
    let x : line.Point ℤ := ⟨Module.Dual.eval ℤ ℤ 1, (line.holds_iff _).mpr bot_le⟩
    (∃ G : Graph line line, G.generic = line.universal ∧ G.app ℤ x = x) ∧
    ¬ ∃ G : Graph line line, G.generic = line.universal ∧ (G.app ℤ x).val = 0 := by
  intro x
  have hi : (Graph.identity line).generic = line.universal := Graph.app_identity _
  refine ⟨⟨_, hi, Graph.app_identity x⟩, ?_⟩
  rintro ⟨G, hg, hz⟩
  rw [Graph.generic_injective (hg.trans hi.symm), Graph.app_identity] at hz
  exact one_ne_zero (show (1 : ℤ) = 0 from DFunLike.congr_fun hz LinearMap.id)

/-- The identity operation with the actual quotient identity as its restriction. -/
def keep : Ambient line line where
  operation := readAmbient line line (AlgHom.id ℤ _)
  restricted := Graph.identity line
  factor := by
    rw [Graph.factors_iff, Graph.pull_identity,
      show ambientPull line line (readAmbient line line (AlgHom.id ℤ _)) = AlgHom.id ℤ _ from
        (ambientEquiv line line).apply_symm_apply _]
    rfl

/-- Sending every linear form to zero still defines a valid ambient substitution. -/
def erase : Ambient line line :=
  (Ambient.equiv line line).symm ⟨SymmetricAlgebra.lift 0, bot_le⟩

/-- Erasure cannot be retained with the identity as its claimed restriction. -/
theorem factor_tests :
    (Graph.identity line).Factors keep.operation ∧
    ¬ (Graph.identity line).Factors erase.operation := by
  refine ⟨keep.factor, fun h => ?_⟩
  have hs : ambientPull line line erase.operation = SymmetricAlgebra.lift 0 :=
    (ambientEquiv line line).apply_symm_apply _
  have he := DFunLike.congr_fun ((Graph.factors_iff _ _).mp h) variableX
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hs, variableX, lift_ι_apply] at he
  exact representative_tests.2 ((Graph.represents_iff _ _ _).mpr he.symm)

/-- The two consistent operations have different restrictions on this line. -/
theorem distinct : Graph.identity line ≠ erase.restricted :=
  fun h => factor_tests.2 (h.symm ▸ erase.factor)

/-- The constant unit substitution on the whole scalar line. -/
def onePoint : Sym ℤ line.ambient →ₐ[ℤ] Sym ℤ line.ambient :=
  SymmetricAlgebra.lift
    ((Algebra.ofId ℤ _).toLinearMap.comp (Module.Dual.eval ℤ line.ambient (1 : ℤ)))

/-- The full constant graph is admissible for the line. -/
def constant : Ambient line line := (Ambient.equiv line line).symm ⟨onePoint, bot_le⟩

/-- In the same ambient class the identity is linear, while the constant
unit violates linearity already at the augmentation of the symmetric algebra. -/
theorem linear_tests :
    (∃ L : ProjectiveTests.LinearGraph line.ambient line.ambient,
      keep.operation = L.graph) ∧
    ¬ ∃ L : ProjectiveTests.LinearGraph line.ambient line.ambient,
      constant.operation = L.graph := by
  constructor
  · refine ⟨ProjectiveTests.LinearGraph.read (𝟙 _), ?_⟩
    apply (ambientEquiv line line).injective
    have hs : ambientPull line line keep.operation = AlgHom.id ℤ _ :=
      (ambientEquiv line line).apply_symm_apply _
    change ambientPull line line _ = ambientPull line line _
    rw [hs, ambientPull_linear]
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro l
    change ι ℤ _ l = symmetricMap _ _ (ι ℤ _ l)
    rw [symmetricMap_ι]
    rfl
  · rintro ⟨L, h⟩
    have he : ambientPull line line constant.operation = onePoint :=
      (ambientEquiv line line).apply_symm_apply _
    rw [h, ← L.read_assemble, ambientPull_linear] at he
    let l : Module.Dual ℤ line.ambient := LinearMap.id
    have hx := DFunLike.congr_fun he (ι ℤ (Module.Dual ℤ line.ambient) l)
    rw [symmetricMap_ι, onePoint, lift_ι_apply] at hx
    have hu := congrArg (SymmetricAlgebra.lift (0 : line.Tuple ℤ)) hx
    rw [lift_ι_apply] at hu
    change (0 : ℤ) = SymmetricAlgebra.lift (0 : line.Tuple ℤ)
      (algebraMap ℤ (Sym ℤ line.ambient) 1) at hu
    rw [map_one, map_one] at hu
    exact zero_ne_one hu

/-- The designated ambient identity has exact degree one. -/
theorem ambient_bound_tests : keep.HasBound 1 ∧ ¬ keep.HasBound 0 := by
  have hs : ambientPull line line keep.operation = AlgHom.id ℤ _ :=
    (ambientEquiv line line).apply_symm_apply _
  constructor
  · intro l
    rw [hs]
    exact (frame.bounded_iff _ _).mpr (frame.degree_linear l)
  · intro h
    have hl := h linear
    rw [hs] at hl
    have he := (frame.bounded_iff variableX 0).mp hl
    rw [variable_degree] at he
    exact Nat.not_succ_le_zero 0 he

/-- The class cannot have any constant representative, despite freedom of choice. -/
theorem quotient_bound_tests :
    (Graph.identity line).HasBound 1 ∧ ¬ (Graph.identity line).HasBound 0 := by
  refine ⟨ambient_bound_tests.1.restrict, fun h => ?_⟩
  obtain ⟨p, hp, hd⟩ := (Graph.hasBound_iff _ _).mp h linear
  have he : p = variableX := class_injective (((Graph.represents_iff _ _ _).mp hp).trans
    ((Graph.represents_iff _ _ _).mp representative_tests.1).symm)
  rw [he, frame.bounded_iff, variable_degree] at hd
  exact Nat.not_succ_le_zero 0 hd

end

end SHIGURE.Reconstruction.ProjectiveEquation.Test
