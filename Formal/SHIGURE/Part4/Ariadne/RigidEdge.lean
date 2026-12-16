import Formal.SHIGURE.Part4.Ariadne.RepairCoordinate

/-! # Admissible edges of the completion in Proposition 11.5a

## Implementation notes

Take diagrams in the ambient category and require strong opcartesian
edge arrows over the composite. This expresses the class of arrows
of Definition 11.4 without taking the lifts as part of the input.
The core equation alone can also hold for noninvertible vertical
endomorphisms. The equivalence below characterizes the exact image.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Selection
variable (R : Selection p q X) (e : Edge V) (f : X e.1 ⟶ X e.2.1)

/-- Edge condition for the fixed diagram. Only the projected value
and the universal property of the operation are specified. -/
def Admissible : Prop := Strong (p ⋙ q) f ∧ p.map f = p.map (R.base e)

/-- Any actual lift gives an admissible operation. -/
theorem admissible_of_lift (c : Vertical (p ⋙ q) (X e.2.1))
    (h : projection p q _ c = R.core e) (k : f = R.original e ≫ arrow c) :
    R.Admissible e f := by
  subst f
  refine ⟨Strong.comp (R.strong e) (Strong.iso _ c.val), ?_⟩
  rw [p.map_comp, R.base_map, ← h, projection_arrow]

/-- Recover the unique lift over the specified core using strong
opcartesianness rather than an assumed factorization. -/
theorem admissible_iff : R.Admissible e f ↔
    ∃! c : Vertical (p ⋙ q) (X e.2.1),
      projection p q _ c = R.core e ∧ f = R.original e ≫ arrow c := by
  constructor
  · rintro ⟨hf, he⟩
    obtain ⟨b, hb, _⟩ := Strong.kernel_difference (R.base_strong e) hf
      (R.base_projected e) he.symm
    refine ⟨inclusion p q _ b * R.lift e, ⟨?_, ?_⟩, ?_⟩
    · rw [map_mul, projection_inclusion, one_mul, R.over]
    · rw [arrow_mul, inclusion_arrow, ← Category.assoc]
      exact hb.symm
    · rintro c ⟨_, hc⟩
      apply (Repair.lift_iff R e _ _).mp
      rw [← hc, arrow_mul, inclusion_arrow, ← Category.assoc]
      exact hb.symm
  · rintro ⟨c, ⟨hc, k⟩, _⟩
    exact R.admissible_of_lift e f c hc k

end Selection
end SHIGURE.Ariadne
