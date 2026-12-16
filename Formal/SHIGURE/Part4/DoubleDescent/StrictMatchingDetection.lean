import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingData

/-! # Local detection of fixed conditions in Proposition 10.10

## Implementation notes

The full context of a retained declaration lies in every piece
containing that name. Use one such piece to recover the condition.
No finiteness or nonemptiness hypothesis is needed.
-/

noncomputable section
namespace SHIGURE.StrictMatching
open CategoryTheory DeclarationContext
open DeclFields (scope inside)
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (T : Tests P) (K : DeclarationCover U)

/-- The fixed requirements on an ordinary model are detected on every declaration cover. -/
theorem fixed_iff (X : Native U) :
    fixed T X ↔ ∀ i, fixed T ((Selected.modelRestriction (K.subset i)).obj X) := by
  refine ⟨fun h i => cut T (K.subset i) h, fun h d hd => ?_⟩
  obtain ⟨i, hi⟩ := K.covers hd
  rw [← Selected.modelRestriction_comp (K.subset i) (inside hi)]
  exact h i d hi

/-- The same verification applies to actual maps, including noninvertible ones. -/
theorem fixedMap_iff {X Y : Native U} (f : X ⟶ Y) :
    fixedMap T f ↔ ∀ i, fixedMap T ((Selected.modelRestriction (K.subset i)).map f) := by
  refine ⟨fun h i => cut_map T (K.subset i) h, fun h d hd => ?_⟩
  obtain ⟨i, hi⟩ := K.covers hd
  rw [← Selected.modelRestriction_comp (K.subset i) (inside hi)]
  exact h i d hi

/-- Assembly is strict on the ordinary models at every patch. -/
theorem glue_piece (A : OrdinaryMatch K.piece) (i : K.Index) :
    (Selected.modelRestriction (K.subset i)).obj (K.ordinaryGlue.obj A) = A.pieceModel i :=
  (K.ordinaryRead_obj _ i).symm.trans
    (congrArg (fun B : OrdinaryMatch K.piece => B.pieceModel i) (K.ordinaryGlue_read A))

/-- Unique global interpretation with the prescribed components and fixed conditions. -/
theorem unique_object (A : OrdinaryMatch K.piece) (h : ∀ i, fixed T (A.pieceModel i)) :
    ∃! X : Native U, fixed T X ∧ ∀ i,
      (Selected.modelRestriction (K.subset i)).obj X = A.pieceModel i := by
  refine ⟨K.ordinaryGlue.obj A, ⟨(fixed_iff T K _).mpr ?_, glue_piece K A⟩, ?_⟩
  · intro i
    rw [glue_piece]
    exact h i
  · exact fun X hx => (K.existsUnique_ordinary_glue A).unique hx.2 (glue_piece K A)

end SHIGURE.StrictMatching
