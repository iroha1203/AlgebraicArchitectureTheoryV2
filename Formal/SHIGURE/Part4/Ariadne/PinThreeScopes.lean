import Formal.SHIGURE.Part4.Ariadne.PinThreeImage

/-! # Exhaustion of scopes in the example of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

/-- The shared presentation of Proposition 11.10 is finite. -/
theorem shared_finite : sharedCells.IsFinite where
  vertices := Finite.of_surjective (fun _ : Unit => SingleObj.star Unit)
    (by intro x; cases x; exact ⟨(), rfl⟩)
  edges := Finite.of_surjective (fun _ : Unit => z) (fun e => ⟨(), (only_z e).symm⟩)
  faces := inferInstanceAs (Finite Empty)
  triples := inferInstanceAs (Finite Empty)

/-- There are no shared candidates. Every choice of the internal
permission therefore agrees on W. -/
theorem same_scope (b allow : Bool) (S : Set common.Candidate) (e : common.Candidate) :
    candidateName common ref (fun _ => 0) (layout E I b) (unit E I) (fun _ => 0)
      (region E I b) e ∈ scope E I b allow ↔ e ∈ S :=
  False.elim e.property

/-- No other permission set is omitted from the two computations. -/
theorem scopes (b : Bool) (U : Set (layout E I b).Candidate) :
    U = scope E I b false ∨ U = scope E I b true := by
  let y : (layout E I b).Candidate := ⟨loop E I .y, rfl⟩
  have h (e : (layout E I b).Candidate) : e = y := Subtype.ext e.property
  by_cases hy : y ∈ U
  · right
    ext e
    exact ⟨fun _ => rfl, fun _ => (h e).symm ▸ hy⟩
  · left
    ext e
    exact ⟨fun he => (hy ((h e) ▸ he)).elim, fun he => (Bool.false_ne_true he).elim⟩

end SHIGURE.Ariadne.Pin.Three
