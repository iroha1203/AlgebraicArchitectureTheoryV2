import Formal.SHIGURE.Part4.Ariadne.FreezeInputData

/-! # Natural inclusion of scoped cohomology in Theorem 11.23

The inverse image in (11.4) reflects changes for every enlargement of
permissions. This part of the theorem works before choosing a dual.
-/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate}

variable {R} (H : Frame K R)

/-- Theorem 11.23 for nested scopes. A closed correction whose class
vanishes after enlargement already comes from an allowed vertex label. -/
theorem incH1_injective (i : S ⊆ T) : Function.Injective (L.incH1 H i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c
  obtain ⟨z, rfl⟩ := Cohomology.onto (L.d0 R S) (L.d1 R S) (L.d1_d0 S H) c
  intro h
  apply (L.class1_zero_iff S H z).mpr
  apply (reflect_change L R i z.val).mp
  exact (L.class1_zero_iff T H (L.incZ1 R i z)).mp h

/-- The embedding of Theorem 11.23 uses the map of Theorem 11.5
with every candidate permitted in the target complex. -/
theorem incH1_univ_injective (S : Set L.Candidate) :
    Function.Injective (L.incH1 H (Set.subset_univ S)) :=
  incH1_injective L H (Set.subset_univ S)

/-- Naturality in Theorem 11.23. Passing through any intermediate
scope preserves the embedding into the full cohomology group. -/
theorem incH1_univ_comp (i : S ⊆ T) :
    (L.incH1 H (Set.subset_univ T)).comp (L.incH1 H i) =
      L.incH1 H (Set.subset_univ S) :=
  AddMonoidHom.ext fun c => L.incH1_trans H i (Set.subset_univ T) c

end SHIGURE.Ariadne.Freeze
