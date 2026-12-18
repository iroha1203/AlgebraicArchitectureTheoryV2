import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientProduct
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # Changing coefficients in the actual row complex -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- The complex of all protocol rows with the indicated coefficients. -/
abbrev D (A : Type) [CommRing A] := Pair.complex (diff A)

variable {A B : Type} [CommRing A] [CommRing B]

/-- The cochain map from an additive map of coefficients. -/
def changeMap (f : A →+ B) : D A ⟶ D B :=
  regrade.map (Two.map (diff A) (diff B) (each f) (each f) (comm f))

/-- Degree zero applies the coefficient map to the unknowns. -/
theorem source_map (f : A →+ B) (x : (D A).X 0) :
    Pair.source (diff B) ((changeMap f).f 0 x) = each f (Pair.source (diff A) x) :=
  congrArg (fun y : ULift.{0} (ℕ → B) => y.down)
    (coordinates_apply (Two.map (diff A) (diff B) (each f) (each f) (comm f))
      (a := 0) (b := 0) rfl x)

/-- Degree one uses the same coefficient map on the residuals. -/
theorem target_map (f : A →+ B) (x : (D A).X 1) :
    Pair.target (diff B) ((changeMap f).f 1 x) = each f (Pair.target (diff A) x) :=
  congrArg (fun y : ULift.{0} (ℕ → B) => y.down)
    (coordinates_apply (Two.map (diff A) (diff B) (each f) (each f) (comm f))
      (a := 1) (b := 1) rfl x)

/-- All other integer degrees carry a single element. -/
theorem outside (A : Type) [CommRing A] {i : ℤ} (h : i ≠ 0) (k : i ≠ 1) :
    Subsingleton ((D A).X i) := by
  by_cases hi : ∃ a, (ComplexShape.embeddingUpIntGE 0).f a = i
  · obtain ⟨a,rfl⟩ := hi
    match a with
    | 0 => exact (h rfl).elim
    | 1 => exact (k rfl).elim
    | n+2 =>
      haveI : Subsingleton ((Two.bundle (diff A)).X (n+2)) :=
        inferInstanceAs (Subsingleton PUnit.{1})
      exact (coordinates (Two.bundle (diff A)) (a := n+2) rfl).injective.subsingleton
  · exact absent _ _ (not_exists.mp hi)

end SHIGURE.Coefficient
