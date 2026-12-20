import Formal.SHIGURE.Part6.RepairObservation.Network.AffineFace

/-! # Primitive parameter data for the affine network of Construction 21.1

## Implementation notes

The data specify all edge and face coefficients on the ambient parameter
module. Taking linear maps into arrays avoids a choice of coordinates on
the input or state module. The fixed and three-cell conditions are tested
separately, so the same operations can also be evaluated off their locus.
-/

namespace SHIGURE.Ariadne.Network
open Quiver
universe u p v w t r s
variable {V : Type w} [Quiver.{t} V]

/-- Data of (21.2) over the field of Construction 21.1 or a commutative
coefficient ring as in the integral and overwrite equations. -/
@[ext]
structure Primitives (R : Type u) (P : Type p) (A : Type v)
    [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
    (K : Cells.{w,t,r,s} V) where
  /-- The common invertible linear part of every reference edge. -/
  M : Edge V → A ≃ₗ[R] A
  /-- Reference translations at parameter zero. -/
  t₀ : Edge V → A
  /-- Variation of all edge translations with the parameter. -/
  T : P →ₗ[R] (Edge V → A)
  /-- Face comparisons at parameter zero. -/
  c₀ : K.F → A
  /-- Variation of the specified comparisons. -/
  C : P →ₗ[R] (K.F → A)

namespace Primitives
variable {R : Type u} {P : Type p} {A : Type v}
  [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  {K : Cells.{w,t,r,s} V} (D : Primitives R P A K)

/-- The full vector of primitive edge translations at the supplied parameter. -/
def translations (v : P) : Edge V → A := D.t₀ + D.T v

/-- The prescribed vectors of all face comparisons in (21.2). -/
def comparisons (v : P) : K.F → A := D.c₀ + D.C v

/-- The reference operation on a named edge, evaluated on a state. -/
def edge (v : P) (e : Edge V) (a : A) : A := D.M e a + D.translations v e

/-- The specified face translation as an operation on states. -/
def compare (v : P) (f : K.F) (a : A) : A := D.comparisons v f + a

/-- The edge formula (21.2), with the two contributions to the shift separated. -/
theorem edge_apply (v : P) (e : Edge V) (a : A) :
    D.edge v e a = D.M e a + D.t₀ e + D.T v e :=
  (add_assoc _ _ _).symm

/-- Evaluate the face comparison in (21.2). -/
theorem compare_apply (v : P) (f : K.F) (a : A) :
    D.compare v f a = D.c₀ f + D.C v f + a := rfl

/-- Path evaluation really appends the named reference operation. -/
theorem evaluate_cons_edge {x y z : V} (v : P) (w : Path x y) (e : y ⟶ z) (a : A) :
    evaluate D.M (D.translations v) (w.cons e) a =
      D.edge v ⟨y, z, e⟩ (evaluate D.M (D.translations v) w a) := rfl

/-- Actual signed face discrepancies from (21.2). -/
def delta (v : P) : K.F → A := signedDefect D.M K (D.translations v) (D.comparisons v)

/-- Input coefficients of all face discrepancies, computed using the paths. -/
def defectMap : P →ₗ[R] (K.F → A) := defectLinear D.M K D.T D.C

/-- The coefficient of a given direction takes contributions from both paths. -/
theorem defectMap_apply (v : P) (f : K.F) :
    D.defectMap v f =
      D.C v f + (translation D.M (K.left f) (D.T v) - translation D.M (K.right f) (D.T v)) :=
  rfl

/-- Construction 21.1. The primitive composition determines both affine
coefficients of the defect, including when the origin fails a fixed law. -/
theorem delta_affine (v : P) :
    D.delta v = signedDefect D.M K D.t₀ D.c₀ + D.defectMap v :=
  signedDefect_affine D.M K D.T D.C D.t₀ D.c₀ v

/-- Read the computed constant term as an actual discrepancy at input zero. -/
theorem delta_zero : D.delta 0 = signedDefect D.M K D.t₀ D.c₀ := by
  rw [D.delta_affine, map_zero, add_zero]

/-- An edge correction postcomposes the operation of this particular input. -/
theorem corrected_edge (v : P) (h : Edge V → A) (e : Edge V) (a : A) :
    D.M e a + (D.translations v + h) e = h e + D.edge v e a := by
  change D.M e a + (D.translations v e + h e) = h e + (D.M e a + D.translations v e)
  rw [← add_assoc, add_comm]

/-- Equations (21.1) and (21.2) at the level of all named faces. In the
integral case these are the signed coefficients used in (21.14). -/
theorem corrected_iff
    (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
    (v : P) (h : Edge V → A) :
    (∀ f a, D.compare v f (evaluate D.M (D.translations v + h) (K.left f) a) =
      evaluate D.M (D.translations v + h) (K.right f) a) ↔
      faceMap D.M K h = -D.delta 0 + (-D.defectMap) v := by
  refine (corrected_laws_iff D.M K (D.translations v) (D.comparisons v) h align).trans ?_
  change (faceMap D.M K h = -D.delta v) ↔ _
  rw [D.delta_zero, D.delta_affine, neg_add, LinearMap.neg_apply]

end Primitives
end SHIGURE.Ariadne.Network
