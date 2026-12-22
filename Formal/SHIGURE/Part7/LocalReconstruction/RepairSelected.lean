import Formal.SHIGURE.Part7.LocalReconstruction.RepairExactProjection

/-! # Prescribed labels under permission inclusions (Theorem 22.5)

## Implementation notes

For each fixed label, the inverse on physical repairs is a section.
Keep its full arrow map when changing permission sets by cancelling the
faithful projection to the tower. Its object map must be compared first,
since the projection identifies distinct labels. In the strict chart
the label is unique and the same projection is a bijection on objects.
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

variable (H L S) (c : W ≃ (∀ i, J i))

/-- All comparisons of the original tower lift uniquely, even when the
chart admits no global choice of label. -/
def physicalHoms (A B : Local H L S c) :
    (A ⟶ B) ≃ ((physical H L S c).obj A ⟶ (physical H L S c).obj B) :=
  ((tableEquivalence H L S c).fullyFaithfulFunctor.homEquiv).trans
    (Table.physicalHoms H L S _ _)

/-- The lift is the inverse of the actual map to the tower. -/
theorem physicalHoms_apply {A B : Local H L S c} (f : A ⟶ B) :
    physicalHoms H L S c A B f = (physical H L S c).map f := rfl

/-- For the strict identification, physical projection is bijective on objects. -/
def strictObjects : Local H L S Table.strictChart ≃ Repair H L S :=
  (physicalObjects H L S Table.strictChart).trans (Equiv.prodUnique _ _)

/-- If a specified inverse uses equalities as its counit components,
projection recovers every object and arrow literally. -/
private theorem section_image {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} (p : F.FullyFaithful) (G : B → A) (e : ∀ a, F.obj (G a) = a) :
    Relative.Specified.assembly p G (fun a => eqToIso (e a)) ⋙ F = 𝟭 _ := by
  refine CategoryTheory.Functor.ext e ?_
  intro x y g
  exact Relative.Specified.assembly_map p G (fun a => eqToIso (e a)) g

/-- Inserting the chosen label on an actual repair and then reading its
operations at zero gives the identical physical functor. -/
theorem physical_section (w : W) :
    (physicalEquivalence H L S c w).inverse ⋙ physical H L S c = 𝟭 _ := by
  change (Table.physicalEquivalence c H L S w).inverse ⋙
    Table.toFamily c H L S ⋙ (solutions H L S c).functor ⋙
    project H L S c ⋙ Table.toPhysical H L S J = _
  rw [← Functor.assoc (solutions H L S c).functor,
    ← Functor.assoc (Table.toFamily c H L S),
    enter_project, Functor.id_comp]
  exact section_image ((Table.familyEquivalence c H L S).trans
    (ActionRule.toRepairs H L S w)).fullyFaithfulFunctor
      (fun a => (Table.physicalObjects H L S J).symm (a, c w))
      (fun a => congrArg Prod.fst ((Table.physicalObjects H L S J).apply_symm_apply (a, c w)))

variable {L S}

/-- The original physical object and the entire label survive enlargement. -/
theorem enlarge_objects (i : S ⊆ T) (A : Local H L S c) :
    physicalObjects H L T c ((enlarge H c i).obj A) =
      Prod.map (repairInclusion L H i).obj id (physicalObjects H L S c A) := by
  change Table.physicalObjects H L T J ((enlarge H c i ⋙ project H L T c).obj A) = _
  rw [enlarge_project]
  rfl

/-- The specified inverse commutes with permission inclusions, even for
a nonzero shift label and for arrows between distinct repairs. -/
theorem enlarge_inverse (w : W) (i : S ⊆ T) :
    (physicalEquivalence H L S c w).inverse ⋙ enlarge H c i =
      repairInclusion L H i ⋙ (physicalEquivalence H L T c w).inverse := by
  letI : (physical H L T c).Faithful :=
    (physicalEquivalence H L T c w).fullyFaithfulFunctor.faithful
  apply lift_ext (physical H L T c)
  · intro a
    apply (physicalObjects H L T c).injective
    rw [Functor.comp_obj, Functor.comp_obj, enlarge_objects, physical_inverse, physical_inverse]
    rfl
  · rw [Functor.assoc, enlarge_physical, ← Functor.assoc, physical_section, Functor.id_comp,
      Functor.assoc, physical_section, Functor.comp_id]

end SHIGURE.Reconstruction.RepairRule.Native
