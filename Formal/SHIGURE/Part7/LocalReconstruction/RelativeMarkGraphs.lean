import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTransportGraphs

/-! # Recovering both directions of the marks in (20.2a) and Setting 22.4

## Implementation notes

The realization arrow points from the transported input to the new input.
The endpoint comparison points from the endpoint after moving the record
to the transported old endpoint. Use those orientations for the forward
graph and reverse both of them for its inverse. The calculation also
identifies these graph entries after reading the native transport.
-/

noncomputable section

universe u v w b h m i j l n

namespace SHIGURE.Reconstruction.Relative.Presentation

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R) {a b : U} (τ : a ⟶ b)

/-- Read back the input transport and its inverse together, including the
comparison from the model reading. -/
theorem realization_pair :
    (P.realizationMark τ).val =
      ((P.localRecords.mark τ).inv, (P.localRecords.mark τ).hom) := rfl

/-- Query each record in the given family, before testing the marked value against V. -/
theorem endpoint_pair (x : P.records a) :
    ((P.endpointMarks τ).value x).val =
      (((P.localRecords.endpoint.naturality τ).app x).hom,
       ((P.localRecords.endpoint.naturality τ).app x).inv) := rfl

/-- Recover the identification using the input table, the endpoint row and
the two graphs of the given record. -/
def moveMark (x : P.records a)
    (p : Changes.Identification ((P.localRecords.endpoint.app a).obj x) (P.localRecords.input a)) :
    Changes.Identification ((P.localRecords.endpoint.app b).obj
      ((P.localRecords.changes.map τ.toLoc).toFunctor.obj x)) (P.localRecords.input b) :=
  Changes.identification _ _
    ((Changes.identification _ _).symm ((P.endpointMarks τ).value x) ≪≫
      (P.localRecords.models.map τ.toLoc).toFunctor.mapIso
        ((Changes.identification _ _).symm p) ≪≫
      (Changes.identification _ _).symm (P.realizationMark τ))

/-- Both entries of the moved identification use the same three comparisons. -/
theorem moveMark_pair (x : P.records a)
    (p : Changes.Identification ((P.localRecords.endpoint.app a).obj x) (P.localRecords.input a)) :
    let e := ((P.endpointMarks τ).value x).val
    let r := (P.realizationMark τ).val
    let F := (P.localRecords.models.map τ.toLoc).toFunctor
    (P.moveMark τ x p).val = (e.1 ≫ F.map p.val.1 ≫ r.1, r.2 ≫ F.map p.val.2 ≫ e.2) := by
  dsimp only
  exact Prod.ext rfl (Category.assoc _ _ _)

/-- A proposed pair of graphs is the transported identification exactly
when its positive graph satisfies the transport square. Its inverse
is already forced by the two equations of `Changes.Identification`. -/
theorem moveMark_iff (x : P.records a)
    (p : Changes.Identification ((P.localRecords.endpoint.app a).obj x) (P.localRecords.input a))
    (q : Changes.Identification ((P.localRecords.endpoint.app b).obj
      ((P.localRecords.changes.map τ.toLoc).toFunctor.obj x)) (P.localRecords.input b)) :
    q = P.moveMark τ x p ↔
      q.val.1 ≫ (P.realizationMark τ).val.2 = ((P.endpointMarks τ).value x).val.1 ≫
        (P.localRecords.models.map τ.toLoc).toFunctor.map p.val.1 := by
  constructor
  · rintro rfl
    rw [moveMark_pair, Category.assoc, Category.assoc, (P.realizationMark τ).property.1,
      Category.comp_id]
  · intro h
    apply (Changes.identification _ _).symm.injective
    apply Iso.ext
    change q.val.1 = (P.moveMark τ x p).val.1
    rw [moveMark_pair]
    dsimp only
    rw [← Category.assoc, ← h, Category.assoc, (P.realizationMark τ).property.2,
      Category.comp_id]

/-- The inverse graph of a transported mark also satisfies the reverse square. -/
theorem moveMark_inverse (x : P.records a)
    (p : Changes.Identification ((P.localRecords.endpoint.app a).obj x) (P.localRecords.input a)) :
    (P.realizationMark τ).val.1 ≫ (P.moveMark τ x p).val.2 =
      (P.localRecords.models.map τ.toLoc).toFunctor.map p.val.2 ≫
        ((P.endpointMarks τ).value x).val.2 := by
  rw [moveMark_pair]
  dsimp only
  rw [← Category.assoc, (P.realizationMark τ).property.1, Category.id_comp]

/-- Assembly recovers the transported mark supplied to the evaluation in (20.2a). -/
theorem moveMark_assemble (x : P.Fixed a) :
    (Changes.identification _ _).symm (P.moveMark τ x.fst (Changes.identification _ _ x.iso)) =
      ((P.readFixed b).obj ((R.carry τ).obj ((P.assembleFixed a).obj x))).iso :=
  P.carry_mark τ x

end SHIGURE.Reconstruction.Relative.Presentation
