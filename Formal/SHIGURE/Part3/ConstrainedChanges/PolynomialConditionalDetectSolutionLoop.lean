import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Detecting nonidentity loops on the recovered solutions

## Implementation notes

The positive and negative sets are the full and empty subsets
of the same discrete value type. No invariance of the identification
under a change of its representative is required.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

/-- An invisible loop stays invisible at the chosen end after
transport along a commuting square of Construction 8.8. -/
theorem endpointLoop_map {C C' M M' : Type*}
    [Category* C] [Category* C'] [Category* M] [Category* M']
    (L : C ⥤ C') (B : M ⥤ M') (F : C ⥤ M) (G : C' ⥤ M')
    (q : L ⋙ G ≅ F ⋙ B) {x : C} (m : x ⟶ x) (h : F.map m = 𝟙 _) :
    G.map (L.map m) = 𝟙 _ := by
  apply (cancel_mono (q.hom.app x)).mp
  rw [Category.id_comp]
  exact (q.hom.naturality m).trans (by rw [Functor.comp_map, h, B.map_id]; exact Category.comp_id _)

/-- Construction 8.8 and Corollary 8.9. The full predicate
retains a loop invisible at the endpoint. The empty predicate
excludes even objects, for the same evaluation and fixed end. -/
theorem detectSolutionLoop {C M D N Z : Type*} [Category* C] [IsGroupoid C]
    [Category* M] [Category* D] [Category* N]
    (F : C ⥤ M) (a : M) (c : C) (i : F.obj c ≅ a)
    (m : c ⟶ c) (ne : m ≠ 𝟙 c) (fix : F.map m = 𝟙 _)
    (E : EndpointFiber F a ⥤ Discrete Z)
    (yes : D ≌ EvaluatedFiber E Set.univ)
    (no : N ≌ EvaluatedFiber E ∅) :
    (∃ (x : D) (t : x ⟶ x), t ≠ 𝟙 x) ∧ ¬ Nonempty N := by
  constructor
  · let x := endpointFiberObj F a c i
    let h := endpointFiberHom F a (x := x) (y := x) m (by rw [fix]; exact Category.id_comp _)
    let y : EvaluatedFiber E Set.univ := ⟨x, ⟨⟨(E.obj x).as, trivial⟩⟩, Iso.refl _⟩
    let g := evaluatedHomEquiv E Set.univ y y h
    refine ⟨yes.inverse.obj y, yes.inverse.map g, fun eq => ne ?_⟩
    have he := yes.inverse.map_injective (eq.trans (yes.inverse.map_id y).symm)
    exact congrArg (fun t : y ⟶ y => t.fst.fst) he
  · rintro ⟨x⟩
    exact (no.functor.obj x).snd.as.property

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
