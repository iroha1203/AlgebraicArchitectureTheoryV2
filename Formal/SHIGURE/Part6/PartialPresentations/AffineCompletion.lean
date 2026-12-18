import Formal.SHIGURE.Part6.PartialPresentations.Obstruction
import Formal.SHIGURE.Part6.PartialPresentations.RecordFamily

/-! # Recovering completions from primitive coordinates (Theorem 18.3)

## Implementation notes

An affine presentation supplies the coordinate correspondence of (18.1).
Decoding is required only on actual solutions. No feasibility test or
particular solution is supplied, and the coordinate map need not separate
worlds with the same relevant primitive data. This suffices to transport
any later observation depending on these coordinates.
-/

namespace SHIGURE.Observation

open Smith Matrix
universe u v
variable {σ : Signature.{u}} {F : Frame σ} {R : Type v} [CommRing R] {m n k : ℕ}

/-- Exact representation of the possible primitive coordinates, with recovery. -/
structure Affine (P : Presentation F) (S : Smith.System R m n k) where
  /-- Read the primitive coordinates of a candidate. -/
  coord : World F → Fin n → R
  /-- Every structural completion satisfies (18.1). -/
  sound : ∀ w ∈ P.Comp, S.Admits (coord w)
  /-- Reconstruct the structure and assignment at an admissible coordinate. -/
  decode : ∀ x, S.Admits x → ↥P.Comp
  /-- The reconstruction has exactly the prescribed coordinates. -/
  recover : ∀ x hx, coord (decode x hx).val = x

namespace Affine

variable {P : Presentation F} {S : Smith.System R m n k} (a : Affine P S)

/-- Primitive coordinate image of all completions, including the inconsistent case. -/
theorem image_iff (x) : (∃ w ∈ P.Comp, a.coord w = x) ↔ S.Admits x :=
  ⟨fun ⟨w, hw, e⟩ => e ▸ a.sound w hw,
    fun h => ⟨_, (a.decode x h).property, a.recover x h⟩⟩

include a in
/-- Feasibility of the affine system is equivalent to structural consistency. -/
theorem nonempty_iff : P.Comp.Nonempty ↔ ∃ x, S.Admits x :=
  ⟨fun ⟨w, hw⟩ => ⟨_, a.sound w hw⟩, fun ⟨x, h⟩ => ⟨_, (a.decode x h).property⟩⟩

variable [IsDomain R] [DecidableEq R] (D : Strategy R)

/-- All coordinates over a given completion, the form needed in Proposition 18.9. -/
theorem all_coordinates {w} (hw : w ∈ P.Comp) (x) :
    (∃ y ∈ P.Comp, a.coord y = x) ↔ ∃ t, x = a.coord w + S.directions D *ᵥ t :=
  (a.image_iff x).trans (S.all_points D (a.sound w hw) x)

/-- Decide and realize the fiber, or save a contradictory row. -/
def test : Check P (Obstruction S D) :=
  match h : S.solve D with
  | some x => .found (a.decode x (S.solve_some D h))
  | none =>
    let e := obstructionOf S D h
    .failed e (fun hw => e.impossible (a.nonempty_iff.mp hw))

/-- Theorem 18.3 over the integers, using the generating matrix as given. -/
def integerTest {L : Smith.System ℤ m n k} (b : Affine P L) :
    Check P (Obstruction L integerStrategy) :=
  b.test integerStrategy

/-- Theorem 18.3 over an effective field, using elimination with unit pivots. -/
def fieldTest {K : Type v} [Field K] [DecidableEq K] {L : Smith.System K m n k}
    (b : Affine P L) : Check P (Obstruction L (fieldStrategy K)) :=
  b.test (fieldStrategy K)

end Affine
end SHIGURE.Observation
