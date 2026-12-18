import Formal.SHIGURE.Part6.PartialPresentations.RowFilter
import Formal.SHIGURE.Part6.PartialPresentations.AffineCompletion
import Formal.SHIGURE.Part6.PartialPresentations.MinimalInconsistency

/-! # One affine presentation for all deletion tests (Theorem 18.3)

## Implementation notes

Only the fixed background needs a decoder. The equations for individual
records are specified once on that background. We derive the coordinate
correspondence at every intermediate stage by retaining the labelled
rows. No tests on intermediate presentations are part of the input.
-/

namespace SHIGURE.Observation

open Smith Matrix
universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v} [DecidableEq ι]
  {R : Type w} [CommRing R] {m n k : ℕ}

/-- Background coordinates and the finite block of rows for each record. -/
structure RowEncoding (P : Family F ι) (S : Smith.System R m n k)
    (owner : Fin m → Option ι) where
  /-- The unlabelled equations encode precisely the background coordinates. -/
  base : Affine (P.select ∅) (restrictRows S owner ∅)
  /-- Each record is represented by all rows carrying its label. -/
  record : ∀ w ∈ P.background, ∀ i, Entry.Matches w (P.entry i) ↔
    ∀ j, owner j = some i → (S.constraints *ᵥ base.coord w) j = S.target j

namespace RowEncoding

variable {P : Family F ι} {S : Smith.System R m n k} {owner : Fin m → Option ι}
  (a : RowEncoding P S owner)

/-- A point of any reduced system still satisfies the fixed background. -/
theorem background {s x} (hx : (restrictRows S owner s).Admits x) :
    (restrictRows S owner ∅).Admits x := by
  obtain ⟨ht, hb, _⟩ := (restrictRows_iff _ _ _ _).mp hx
  exact (restrictRows_iff _ _ _ _).mpr ⟨ht, hb, by simp⟩

/-- Recover all active records at once from the very same primitive coordinate. -/
def selected (s : Finset ι) : Affine (P.select s) (restrictRows S owner s) where
  coord := a.base.coord
  sound := by
    intro w hw
    obtain ⟨hb, he⟩ := (P.mem_select _ _).mp hw
    have h := a.base.sound w (by rwa [P.select_empty])
    obtain ⟨ht, h₀, _⟩ := (restrictRows_iff _ _ _ _).mp h
    exact (restrictRows_iff _ _ _ _).mpr
      ⟨ht, h₀, fun i hi => (a.record w hb i).mp (he i hi)⟩
  decode := fun x hx =>
    let w := a.base.decode x (background hx)
    ⟨w.val, by
      have hb : w.val ∈ P.background := P.select_empty ▸ w.property
      refine (P.mem_select _ _).mpr ⟨hb, fun i hi => (a.record _ hb i).mpr ?_⟩
      have e : a.base.coord w.val = x := a.base.recover _ _
      rw [e]
      exact ((restrictRows_iff _ _ _ _).mp hx).2.2 i hi⟩
  recover := fun x hx => a.base.recover x (background hx)

variable [IsDomain R] [DecidableEq R] (D : Strategy R)

/-- Use a newly computed elimination and diagnostic on the smaller matrix. -/
def test : P.Test (fun s => Obstruction (restrictRows S owner s) D) :=
  fun s => (a.selected s).test D

/-- The affine deletion algorithm with all witnesses and contradictory rows. -/
def minimize (xs : List ι) (h : ¬ (P.select xs.toFinset).Comp.Nonempty) :=
  Family.minimize (a.test D) xs h

/-- The returned labels are inconsistent and every strict subfamily is feasible. -/
theorem minimal (xs : List ι) (h : ¬ (P.select xs.toFinset).Comp.Nonempty) :
    let s := (a.minimize D xs h).2.core
    s ⊆ xs.toFinset ∧ ¬ (P.select s).Comp.Nonempty ∧
      (∀ t ⊂ s, (P.select t).Comp.Nonempty) ∧ (s = ∅ ↔ ¬ P.background.Nonempty) :=
  Family.minimize_spec (a.test D) xs h

end RowEncoding
end SHIGURE.Observation
