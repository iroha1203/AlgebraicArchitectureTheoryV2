import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeSquare

/-! # Permission inclusions for native conditional repairs (Theorem 22.5)

## Implementation notes

The only restriction that changes is the set of forbidden edges. Keep
the full operation graphs and all label coordinates, then supply the
unique empty-source and singleton witnesses of Proposition 11.5a. The
projection to graph tables is fully faithful, so comparisons introduced
by the two pullbacks cannot add new reidentifications between old objects.
-/

noncomputable section

universe u v w t i j m n s r l o d

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T U : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

open ActionRule ActionData
attribute [local instance] ActionRule.output

variable (H : Frame K R) (c : W ≃ (∀ i, J i))

/-- Include the same records with the new, weaker forbidden-edge checks. -/
def enlarge (i : S ⊆ T) : Local H L S c ⥤ Local H L T c :=
  project H L S c ⋙ Table.enlarge H J i ⋙ Table.toFamily c H L T ⋙ (solutions H L T c).functor

/-- Projection to graph tables commutes on every operation and comparison,
not only on the values taken at the origin. -/
theorem enlarge_project (i : S ⊆ T) :
    enlarge H c i ⋙ project H L T c = project H L S c ⋙ Table.enlarge H J i := by
  change project H L S c ⋙ Table.enlarge H J i ⋙ Table.toFamily c H L T ⋙
    (solutions H L T c).functor ⋙ project H L T c = _
  rw [enter_project, Functor.comp_id]

/-- The comparison from the Chapter 8 family commutes with enlargement. -/
theorem enlarge_solutions (i : S ⊆ T) :
    (solutions H L S c).functor ⋙ enlarge H c i =
      Table.enlargeFamily H W i ⋙ (solutions H L T c).functor := by
  change ((solutions H L S c).functor ⋙ project H L S c) ⋙ Table.enlarge H J i ⋙
    Table.toFamily c H L T ⋙ (solutions H L T c).functor = _
  rw [project_solutions, ← Functor.assoc (Table.enlarge H J i), Table.enlarge_toFamily,
    ← Functor.assoc (Table.fromFamily c H L S), ← Functor.assoc (Table.fromFamily c H L S),
    Table.fromFamily_toFamily, Functor.id_comp]

/-- Compose two inclusions after a common projection, without reducing
the categories of marked objects during the calculation. -/
private theorem through {A B C A' B' C' : Type*} [Category* A] [Category* B]
    [Category* C] [Category* A'] [Category* B'] [Category* C']
    (f : A ⥤ B) (l : A ⥤ A') (m : B ⥤ B') (i : A' ⥤ B') (j : B' ⥤ C')
    (k : A' ⥤ C') (r : C' ⥤ C) (h : f ⋙ m = l ⋙ i) (hij : i ⋙ j = k) :
    f ⋙ m ⋙ j ⋙ r = l ⋙ k ⋙ r := by
  rw [← Functor.assoc, h, Functor.assoc, ← Functor.assoc i, hij]

/-- Including through a middle permission set gives the same entire functor. -/
theorem enlarge_comp (i : S ⊆ T) (j : T ⊆ U) :
    enlarge H c i ⋙ enlarge H c j = enlarge H c (i.trans j) :=
  through (enlarge H c i) (project H L S c) (project H L T c)
    (Table.enlarge H J i) (Table.enlarge H J j) (Table.enlarge H J (i.trans j))
    (Table.toFamily c H L U ⋙ (solutions H L U c).functor)
    (enlarge_project H c i) (Table.enlarge_comp H J i j)

/-- All stabilizers and all comparisons between old objects are recovered. -/
def enlargeFullyFaithful (i : S ⊆ T) : (enlarge H c i).FullyFaithful :=
  letI := project_isEquivalence H L S c
  ((project H L S c).asEquivalence.fullyFaithfulFunctor).comp
    ((Table.enlargeFullyFaithful H J i).comp
      ((Table.fullyFaithful c H L T).comp (solutions H L T c).fullyFaithfulFunctor))

/-- The comparison to all actual lifts and vertex reidentifications commutes
with the specified inclusion in the original tower. -/
theorem enlarge_physical (i : S ⊆ T) :
    enlarge H c i ⋙ physical H L T c = physical H L S c ⋙ repairInclusion L H i := by
  change (enlarge H c i ⋙ project H L T c) ⋙ Table.toPhysical H L T J = _
  rw [enlarge_project, Functor.assoc, Table.enlarge_toPhysical]
  rfl

end SHIGURE.Reconstruction.RepairRule.Native
