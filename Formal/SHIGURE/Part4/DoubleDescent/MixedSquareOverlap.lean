import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareCoefficient
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareDeclaration

/-! # The two directions on the actual fiber product in Example 10.5

## Implementation notes

Use the shared sort of the two distinct declaration contexts. Pull the
two declaration edges to the fiber product along its projections. The
coefficient charts compare the first member to the second, so use their
inverse to follow the orientation from b to a in (10.1).
-/

noncomputable section
namespace SHIGURE.MixedSquare.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying ConstSplit

variable {S : Scheme.{0}} (C : Scheme.OpenCover.{0} S) (a b : C.I₀)

/-- Read the four edges of the two descent data on their common overlap. -/
def overlap (e : two (C.X a) ≅ two (C.X a)) (f : two (C.X b) ≅ two (C.X b)) :
    Edges (two (CoverOverlap C a b)) (two (CoverOverlap C a b))
      (two (CoverOverlap C a b)) (two (CoverOverlap C a b)) where
  right := ((coeffCharts C).transition a b).symm
  top := (Scheme.zariskiTopology.overMapPullback (Type 0)
    (pullback.fst (C.f a) (C.f b))).mapIso (theta _ e false true)
  bottom := (Scheme.zariskiTopology.overMapPullback (Type 0)
    (pullback.snd (C.f a) (C.f b))).mapIso (theta _ f false true)
  left := ((coeffCharts C).transition a b).symm

/-- Equation (10.1) equates the restrictions of the two declaration transitions. -/
theorem overlap_iff (e : two (C.X a) ≅ two (C.X a)) (f : two (C.X b) ≅ two (C.X b)) :
    (overlap C a b e f).Mixed ↔
      pull (pullback.fst (C.f a) (C.f b)) e.hom = pull (pullback.snd (C.f a) (C.f b)) f.hom := by
  unfold overlap
  rw [theta_false_true, theta_false_true, coeffCharts_transition]
  change CommSq (𝟙 _) (pull _ f.hom) (pull _ e.hom) (𝟙 _) ↔ _
  exact ⟨fun h => by simpa using h.w, fun h => ⟨by rw [Category.id_comp, Category.comp_id, h]⟩⟩

/-- On the very same overlap, using identity on both opens works. -/
theorem consistent : (overlap C a b (Iso.refl _) (Iso.refl _)).Mixed := by
  rw [overlap_iff, Iso.refl_hom, Iso.refl_hom, pull_identity, pull_identity]

/-- Changing only the second declaration edge forces identity to equal swap. -/
theorem impossible (x : CoverOverlap C a b) :
    ¬ (overlap C a b (Iso.refl _) (swap _)).Mixed := by
  rw [overlap_iff, Iso.refl_hom, pull_identity, pull_swap]
  exact (swap_ne _ x).symm

/-- In particular no global sheaf on the shared sort can induce all four
specified identifications, even allowing arbitrary choices of local frames. -/
theorem no_global (x : CoverOverlap C a b) (X : ZariskiSheaf S) :
    IsEmpty ((overlap C a b (Iso.refl _) (swap _)).Identifications
      ((Scheme.zariskiTopology.overMapPullback (Type 0)
        (pullback.fst (C.f a) (C.f b) ≫ C.f a)).obj X)) :=
  ⟨fun h => impossible C a b x (Edges.mixed_of_identifications _ h)⟩

end SHIGURE.MixedSquare.Example
