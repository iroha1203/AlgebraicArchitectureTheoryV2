import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Section
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Local
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Global
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Points

/-! # Geometric solutions and the topology of local choice in Example 20.11

## Implementation notes

Compare local choice at the same scheme point for two classes of
neighborhood maps. The étale witnesses are the actual cover and its
diagonal. Every Zariski witness would be a section over a nonempty open.
The last assertion also compares lifted geometric points with the image
of evaluation of regular global sections.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k]

/-- Local choice at a point, for a specified class of neighborhood maps. -/
def LocalAt (P : MorphismProperty Scheme.{u}) (p : torus k) : Prop :=
  ∃ (X : Scheme.{u}) (i : X ⟶ torus k), P i ∧ p ∈ Set.range i ∧
    Nonempty (Section (pullback.fst i (square k)))

/-- At every point an étale neighborhood admits a regular choice. -/
theorem etale_local (h₂ : (2 : k) ≠ 0) (p : torus k) : LocalAt k @Etale p := by
  letI := surjective k
  exact ⟨torus k, square k, etale k h₂, (square k).surjective p, ⟨diagonal k⟩⟩

/-- At no point can a Zariski neighborhood admit a regular choice. -/
theorem zariski_local_impossible (p : torus k) : ¬ LocalAt k @IsOpenImmersion p := by
  rintro ⟨X,i,hi,⟨x,_⟩,⟨s⟩⟩
  letI : IsOpenImmersion i := hi
  exact (no_open_section k i x).false s

/-- Neither of the two geometric solutions can arise by evaluating a
regular global choice. -/
theorem geometric_choices {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ torus k) (h₂ : (2 : k) ≠ 0) :
    Nat.card (Fiber x (square k)) = 2 ∧ Set.range (evaluate x (square k)) = ∅ := by
  refine ⟨two_lifts k x h₂, Set.eq_empty_of_forall_notMem ?_⟩
  rintro _ ⟨s,_⟩
  exact (no_global k).false s

end SHIGURE.Query.Geometric
