import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentStages

/-! # Retained carriers and interpretations in Setting 13.1

## Implementation notes

Writing the native models in the original names gives the two stages a
common sort index. This lets us compare the entire evaluators, including
partial domains, without choosing sample inputs or assuming finite stages.
The arrow formula identifies both endpoints by the same object equalities.
-/

namespace SHIGURE.Fragments

open CategoryTheory DeclarationContext StrictMatching

universe u

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index] (h : Filtered c)
  {i j : c.Index} (a : i ≤ j)

/-- For the inclusion in Setting 13.1, writing the native reduct gives
the literal restriction used by the declaration model category. -/
theorem restriction_write (A : Native (c.piece j)) :
    Selected.writeModel ((Selected.modelRestriction (h.mono a)).obj A) =
      (Selected.writeModel A).restrict (h.mono a) :=
  (Functor.congr_obj (Selected.write_res (h.mono a)) A).symm

/-- Each sort declared at the earlier stage in Setting 13.1 retains its
full carrier, so every input tuple is available for evaluation. -/
theorem restriction_carrier (A : Native (c.piece j))
    {s : P.signature.SortType} (keep : Declaration.sort s ∈ (c.piece i).declarations) :
    (Selected.writeModel ((Selected.modelRestriction (h.mono a)).obj A)).obj.carrier s =
      (Selected.writeModel A).obj.carrier s := by
  rw [restriction_write h a A]
  exact (Selected.writeModel A).obj.restrict_carrier (h.mono a) keep

/-- Under the carrier identifications in Setting 13.1, restriction keeps
the relations, partial domains and graphs of all retained operations and
quantities on every input. -/
theorem restriction_evaluation (A : Native (c.piece j)) :
    (Selected.writeModel ((Selected.modelRestriction (h.mono a)).obj A)).obj.evaluation.pullback
        (le_refl (c.piece i)) (fun s keep x => cast (restriction_carrier h a A (s := s) keep).symm x) =
      (Selected.writeModel A).obj.evaluation.pullback (h.mono a) (fun _ _ x => x) := by
  let G := (Selected.writeModel A).obj
  have same : (Selected.writeModel ((Selected.modelRestriction (h.mono a)).obj A)).obj =
      G.restrict (h.mono a) :=
    congrArg (fun M : Models (c.piece i) => M.obj) (restriction_write h a A)
  calc
    _ = (G.restrict (h.mono a)).evaluation.pullback (le_refl (c.piece i))
        (fun s keep x => cast (G.restrict_carrier (h.mono a) (s := s) keep).symm x) := by
      apply ContextStructure.pullback_along_eq same
      intro s keep x
      rw [cast_cast]
    _ = _ := G.restrict_evaluation_view (h.mono a) (fun _ _ x => x)

/-- The restriction in Setting 13.1 acts on every native arrow by the
declaration reduct, with endpoints identified by `restriction_write`. -/
theorem restriction_write_map {A B : Native (c.piece j)} (f : A ⟶ B) :
    (Selected.writeFunctor (c.piece i)).map ((Selected.modelRestriction (h.mono a)).map f) =
      eqToHom (restriction_write h a A) ≫
        (res (h.mono a)).map ((Selected.writeFunctor (c.piece j)).map f) ≫
        eqToHom (restriction_write h a B).symm :=
  Functor.congr_hom (Selected.write_res (h.mono a)).symm f

end SHIGURE.Fragments
