import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups
import Formal.SHIGURE.Part4.Ariadne.ScopeNative
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Native cohomology of the scoped complex in Theorem 11.5

## Implementation notes

Formula (11.4) uses groups in potentially different universes. Compare
mathlib homology of the bundled complex with the quotients of (11.5)
by removing the universe lift on cycles and their subgroups of images.
This avoids choosing representatives of cohomology classes or imposing
a common universe on the original cochains.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory

namespace Four
universe s u v w t
variable {A : Type u} {B : Type v} {C : Type w} {D : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  (f : A →+ B) (g : B →+ C) (h : C →+ D)
  (fg : ∀ a, g (f a) = 0) (gh : ∀ b, h (g b) = 0)

/-- On cycles of (11.4), lowering a lifted cochain preserves the kernel condition. -/
def lowerCycles : (raised.{s} g).ker ≃+ g.ker where
  toFun b := ⟨b.val.down, congrArg ULift.down (AddMonoidHom.mem_ker.mp b.property)⟩
  invFun b := ⟨ULift.up b.val, congrArg ULift.up (AddMonoidHom.mem_ker.mp b.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

include fg in
/-- The complex equation from (11.4) transports through the universe lift. -/
theorem raised_square (a : ULift.{s} A) :
    raised.{s} g (raised.{s} f a) = 0 :=
  congrArg ULift.up (fg a.down)

/-- The comparison on cycles carries the image of the lifted differential
onto the original image, as required for both quotients in (11.5). -/
theorem lowerCycles_map_range :
    (Cohomology.intoCycles (raised.{s} f) (raised.{s} g)
      (raised_square f g fg)).range.map (lowerCycles.{s} g).toAddMonoidHom =
      (Cohomology.intoCycles f g fg).range := by
  apply SetLike.ext
  intro b
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.down, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨ULift.up a, rfl⟩, rfl⟩

/-- Descend the cycle comparison to the two quotient presentations of (11.5). -/
def lowerCohomology :
    Cohomology.GroupAt (raised.{s} f) (raised.{s} g) (raised_square f g fg) ≃+
      Cohomology.GroupAt f g fg :=
  QuotientAddGroup.congr _ _ (lowerCycles.{s} g) (lowerCycles_map_range f g fg)

/-- In the four-term complex of (11.4), the two consecutive differentials
compute the native homology at their common term. -/
def homologyIsoSegment (n : ℕ) :
    (bundle f g h fg gh).homology (n + 1) ≅
      (ShortComplex.mk (diff f g h n) (diff f g h (n + 1)) (sq f g h fg gh n)).homology := by
  refine (bundle f g h fg gh).homologyIsoSc' n (n + 1) (n + 1 + 1)
    ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl) ≪≫
    ShortComplex.homologyMapIso ?_
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (bundle_d f g h fg gh n).symm
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact (bundle_d f g h fg gh (n + 1)).symm

/-- Apply the abelian group quotient formula to the first three terms of (11.4). -/
def firstCohomologyEquiv :
    (bundle f g h fg gh).homology 1 ≃+ Cohomology.GroupAt f g fg :=
  let e := homologyIsoSegment f g h fg gh 0 ≪≫
    (ShortComplex.mk (diff f g h 0) (diff f g h 1) (sq f g h fg gh 0)).abHomologyIso
  e.addCommGroupIsoToAddEquiv.trans (lowerCohomology.{max u v w t} f g fg)

/-- Apply the abelian group quotient formula to the last three terms of (11.4). -/
def secondCohomologyEquiv :
    (bundle f g h fg gh).homology 2 ≃+ Cohomology.GroupAt g h gh :=
  let e := homologyIsoSegment f g h fg gh 1 ≪≫
    (ShortComplex.mk (diff f g h 1) (diff f g h 2) (sq f g h fg gh 1)).abHomologyIso
  e.addCommGroupIsoToAddEquiv.trans (lowerCohomology.{max u v w t} g h gh)

end Four

namespace Layout
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

/-- Theorem 11.5, the group acting on repair classes is degree-one
cohomology of the native complex for every permission set in (11.4). -/
def homologyOneEquiv :
    (L.scopedComplex H S).homology 1 ≃+ L.H1 S H :=
  Four.firstCohomologyEquiv (L.d0 R S) (L.d1 R S) (L.d2 R) (L.d1_d0 S H) (L.d2_d1 S H)

/-- Theorem 11.5, the obstruction group is degree-two cohomology of
the native complex for every permission set in (11.4). -/
def homologyTwoEquiv :
    (L.scopedComplex H S).homology 2 ≃+ L.H2 S H :=
  Four.secondCohomologyEquiv (L.d0 R S) (L.d1 R S) (L.d2 R) (L.d1_d0 S H) (L.d2_d1 S H)

end Layout
end SHIGURE.Ariadne
