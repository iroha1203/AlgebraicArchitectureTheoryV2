import Formal.SHIGURE.Part7.LocalReconstruction.RelativeMarkGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagramGraphs

/-! # Coherence of the primitive comparisons in Setting 22.4

## Implementation notes

Use `NaturalTables` for the comparison β of Construction 20.5. Separate
isomorphisms at each record would miss the squares for record comparisons.
The realization functor uses the first graph of `realizationMark`, whereas
the pullback defining marked records uses the second. The two inverse laws
transfer the coherence equations between these directions over arbitrary
base arrows.
-/

noncomputable section

universe u v w b h m i j l n

namespace SHIGURE.Reconstruction.Relative.Presentation

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R) {a b : U} (τ : a ⟶ b)

/-- Read β on the two composites of transport and endpoint projection
in the local presentation of Setting 22.4. -/
def endpointTable :
    NaturalTables ((P.localRecords.changes.map τ.toLoc).toFunctor ⋙ P.localRecords.endpoint.app b)
      (P.localRecords.endpoint.app a ⋙ (P.localRecords.models.map τ.toLoc).toFunctor) :=
  NaturalTables.read (P.localRecords.endpoint.naturality τ)

/-- The naturality tests use the same two graphs as `moveMark` in (20.2a). -/
theorem endpointTable_entries : (P.endpointTable τ).entries = P.endpointMarks τ := rfl

/-- Assembly of `endpointTable` recovers the full natural comparison of
Construction 20.5, including its inverse. -/
theorem endpointTable_assemble :
    (P.endpointTable τ).assemble = P.localRecords.endpoint.naturality τ :=
  NaturalTables.assemble_read _

/-- The forward entries of β commute with every transported record comparison. -/
theorem endpointMarks_natural {x y : P.records a} (f : x ⟶ y) :
    (P.localRecords.endpoint.app b).map ((P.localRecords.changes.map τ.toLoc).toFunctor.map f) ≫
        ((P.endpointMarks τ).value y).val.1 =
      ((P.endpointMarks τ).value x).val.1 ≫
        (P.localRecords.models.map τ.toLoc).toFunctor.map ((P.localRecords.endpoint.app a).map f) :=
  (P.endpointTable τ).natural f

/-- The inverse entries of β satisfy the reverse square by the two local
inverse equations in `endpointTable`. -/
theorem endpointMarks_backward {x y : P.records a} (f : x ⟶ y) :
    (P.localRecords.models.map τ.toLoc).toFunctor.map ((P.localRecords.endpoint.app a).map f) ≫
        ((P.endpointMarks τ).value y).val.2 =
      ((P.endpointMarks τ).value x).val.2 ≫
        (P.localRecords.endpoint.app b).map
          ((P.localRecords.changes.map τ.toLoc).toFunctor.map f) :=
  (P.endpointTable τ).backward f

/-- At an identity input the primitive β entry compares the record and
model units of Construction 20.5. -/
theorem endpointMarks_unit (x : P.records a) :
    ((P.endpointMarks (𝟙 a)).value x).val.1 ≫
      (Cat.Hom.toNatIso (P.localRecords.models.mapId ⟨a⟩)).hom.app
        ((P.localRecords.endpoint.app a).obj x) =
      (P.localRecords.endpoint.app a).map
        ((Cat.Hom.toNatIso (P.localRecords.changes.mapId ⟨a⟩)).hom.app x) :=
  P.localRecords.endpoint.unit a x

/-- The three β entries compare successive transports through both
compositors of the moving rule in Setting 22.4. -/
theorem endpointMarks_comp {c : U} (σ : b ⟶ c) (x : P.records a) :
    ((P.endpointMarks (τ ≫ σ)).value x).val.1 ≫
      (Cat.Hom.toNatIso (P.localRecords.models.mapComp τ.toLoc σ.toLoc)).hom.app
        ((P.localRecords.endpoint.app a).obj x) =
      (P.localRecords.endpoint.app c).map
          ((Cat.Hom.toNatIso (P.localRecords.changes.mapComp τ.toLoc σ.toLoc)).hom.app x) ≫
        ((P.endpointMarks σ).value ((P.localRecords.changes.map τ.toLoc).toFunctor.obj x)).val.1 ≫
          (P.localRecords.models.map σ.toLoc).toFunctor.map ((P.endpointMarks τ).value x).val.1 :=
  P.localRecords.endpoint.composition τ σ x

/-- The first graph of `realizationMark` gives the fiber arrow of the
input realization over the specified base arrow. -/
theorem realization_map_fiber :
    ((realization P.localRecords).map τ).fiber = (P.realizationMark τ).val.1 := rfl

/-- Construction 20.5 uses the second graph of `realizationMark` for
the unit comparison of the selected input. -/
theorem realizationMark_inv_unit (a : U) :
    (P.realizationMark (𝟙 a)).val.2 ≫
      (P.localRecords.models.mapId ⟨a⟩).hom.toNatTrans.app (P.localRecords.input a) =
      𝟙 (P.localRecords.input a) :=
  P.localRecords.unit a

/-- The second graphs of the three input marks satisfy the composition
square of the selected input in Construction 20.5. -/
theorem realizationMark_inv_comp {c : U} (σ : b ⟶ c) :
    (P.realizationMark (τ ≫ σ)).val.2 ≫
      (P.localRecords.models.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app (P.localRecords.input a) =
      (P.realizationMark σ).val.2 ≫
        (P.localRecords.models.map σ.toLoc).toFunctor.map (P.realizationMark τ).val.2 :=
  P.localRecords.comp τ σ

/-- The inverse laws recover the model unit as the forward graph of
the identity input arrow in Setting 22.4. -/
theorem realizationMark_unit (a : U) :
    (P.realizationMark (𝟙 a)).val.1 =
      (P.localRecords.models.mapId ⟨a⟩).hom.toNatTrans.app (P.localRecords.input a) := by
  apply (cancel_epi (P.localRecords.mark (𝟙 a)).hom).mp
  exact (P.realizationMark (𝟙 a)).property.2.trans (P.realizationMark_inv_unit a).symm

/-- The forward graph at a composite is the fiberwise composition in
the realization functor, including the model compositor of Setting 22.4. -/
theorem realizationMark_comp {c : U} (σ : b ⟶ c) :
    (P.realizationMark (τ ≫ σ)).val.1 =
      (P.localRecords.models.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app (P.localRecords.input a) ≫
        (P.localRecords.models.map σ.toLoc).toFunctor.map (P.realizationMark τ).val.1 ≫
          (P.realizationMark σ).val.1 := by
  apply (cancel_epi (P.localRecords.mark (τ ≫ σ)).hom).mp
  refine (P.realizationMark (τ ≫ σ)).property.2.trans ?_
  change 𝟙 _ = (P.realizationMark (τ ≫ σ)).val.2 ≫ _
  rw [← Category.assoc, P.realizationMark_inv_comp τ σ, Category.assoc,
    ← CategoryTheory.Functor.map_comp_assoc, (P.realizationMark τ).property.2,
    CategoryTheory.Functor.map_id, Category.id_comp, (P.realizationMark σ).property.2]

end SHIGURE.Reconstruction.Relative.Presentation
