import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMarkGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeExamples

/-! # Transport of the two-point identification in Setting 22.4

## Implementation notes

The fixed rule of Construction 20.5 has a single record. Its endpoint stays
the same under the input exchange, so the transport square must distinguish
two identifications of the very same object. Reading the inverse through
the first inverse law avoids choosing an implementation of categorical inversion.
-/

namespace SHIGURE.Reconstruction.Relative.Examples

open CategoryTheory SolutionFamily SolutionFamily.TwoPoint

/-- For the two-point input of Construction 20.5, both graphs of `moveMark`
exchange the two points. The initial identity mark therefore changes. -/
theorem swap_moveMark_values :
    let P := same (fixed endpoint input)
    let p := Changes.identification model model (Iso.refl _)
    let q := P.moveMark swap ⟨()⟩ p
    (∀ x : Bool, q.val.1.iso.hom x = !x ∧ q.val.2.iso.hom x = !x) ∧ q ≠ p := by
  intro P p q
  have back (x : Bool) := congrArg (fun f : model ⟶ model => f.iso.hom x) q.property.1
  refine ⟨fun x => ⟨rfl, ?_⟩, fun h => ?_⟩
  · cases x
    · exact back true
    · exact back false
  · exact Bool.false_ne_true ((congrArg (fun t : Changes.Identification model model =>
      t.val.1.iso.hom false) h).symm)

/-- The square in `moveMark_iff` accepts the input functor's exchange and
rejects the original identity, even though both are valid inverse pairs. -/
theorem swap_moveMark_square :
    let P := same (fixed endpoint input)
    let p := Changes.identification model model (Iso.refl _)
    let q := Changes.identification model model (input.mapIso (asIso swap))
    let rhs := ((P.endpointMarks swap).value ⟨()⟩).val.1 ≫
      (P.localRecords.models.map swap.toLoc).toFunctor.map p.val.1
    q.val.1 ≫ (P.realizationMark swap).val.2 = rhs ∧
      p.val.1 ≫ (P.realizationMark swap).val.2 ≠ rhs := by
  intro P p q rhs
  constructor
  · apply (P.moveMark_iff swap ⟨()⟩ p q).mp
    apply (Changes.identification model model).symm.injective
    exact Iso.ext rfl
  · intro h
    exact swap_moveMark_values.2 ((P.moveMark_iff swap ⟨()⟩ p p).mpr h).symm

/-- With all values allowed, both primitive graphs in (20.2a) recover
the new evaluation of the distinguished point from the moved mark. -/
theorem swap_value_graphs :
    let P := same (fixed endpoint input)
    let p := Changes.identification model model (Iso.refl _)
    let q := P.moveMark swap ⟨()⟩ p
    let v := TwoPoint.read point ⟨()⟩ ((Changes.identification model model).symm q)
    let A := evaluated ⊤
    (Presentation.valueGraph A swap).apply () false = v ∧
      ((Presentation.allowedGraph A swap).apply () ⟨false, trivial⟩).val = v ∧ v = true := by
  intro P p q v A
  have h : (Presentation.valueGraph A swap).apply () false = v :=
    ((Presentation.valueGraph A swap).graph_iff () false v).mp
      (TwoPoint.read_transport swap ⟨()⟩ (Iso.refl _)).symm
  exact ⟨h, (Presentation.allowed_value A swap ⟨false, trivial⟩).trans h,
    (swap_moveMark_values.1 false).1⟩

end SHIGURE.Reconstruction.Relative.Examples
