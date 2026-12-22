import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyTables

/-! # Local input realizations and moving records (Setting 22.4)

The comparison of the two endpoint projections is composed with actual
record assembly and actual model reading. The same model reading acts on
the selected input. Both comparison cells are therefore coherent before
the evaluation is specified, even for a moving rule.

## Implementation notes

Use the specified pseudofunctors of records and models over the joint base in Setting
22.4. Whiskering their structural comparisons transports the mark used in (20.2a).
The equality of values also uses naturality of the evaluation. Choosing marks
independently at each object would not ensure compatibility with a moving rule.
-/

noncomputable section

universe b h v u w m i j l n

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)

attribute [local instance] native named

/-- The local counterpart of the moving record functors T. -/
def changes : Pseudofunctor (LocallyDiscrete U) Cat.{j,i} :=
  equivalentFiberFamily R.changes P.records (fun a => (P.record a).symm)

/-- Coefficient transport of the actual model tables. -/
def realizations : Pseudofunctor (LocallyDiscrete U) Cat.{l,n} :=
  equivalentFiberFamily R.models P.models (fun a => (P.model a).symm)

/-- Assemble the record component along every base arrow with its original comparison cell. -/
def recordAssembly : FamilyComparison P.changes R.changes :=
  equivalentFiberEvaluation R.changes P.records (fun a => (P.record a).symm)

/-- The model comparison acts on inputs and on the realized endpoints of records by the same
functor. -/
def modelReading : FamilyComparison R.models P.realizations :=
  equivalentFiberRestoration R.models P.models (fun a => (P.model a).symm)

/-- The coherent endpoint comparisons β in the local presentation. -/
def boundary : FamilyComparison P.changes P.realizations :=
  (P.recordAssembly.comp R.endpoint).comp P.modelReading

/-- The local selected realization, including the component on every arrow. -/
def point : FamilyComparison (terminalGroupoidFamily (B := U)) P.realizations :=
  R.point.comp P.modelReading

/-- The comparison of the fixed inputs under arbitrary semantic transport. -/
def mark {a b : U} (τ : a ⟶ b) :
    P.input b ≅ (P.realizations.map τ.toLoc).toFunctor.obj (P.input a) :=
  (P.point.naturality τ).app (Discrete.mk PUnit.unit)

/-- The two unit and composition equations are the comparison laws of the
primitive input, read by the original model comparison. -/
def localRecords : Records.{b,h,j,i,l,n} U where
  changes := P.changes
  groupoid := P.groupoid
  models := P.realizations
  endpoint := P.boundary
  input := P.input
  mark := P.mark
  unit a := by
    refine (P.point.unit a (Discrete.mk PUnit.unit)).trans ?_
    exact (P.model a).functor.map_id _
  comp {a b c} τ σ := by
    refine (P.point.composition τ σ (Discrete.mk PUnit.unit)).trans ?_
    change (P.model c).functor.map (𝟙 (R.input c)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

/-- The transport of records is exactly assembly, application of T and reading. -/
theorem record_map {a b : U} (τ : a ⟶ b) :
    (P.localRecords.changes.map τ.toLoc).toFunctor =
      (P.record a).inverse ⋙ (R.changes.map τ.toLoc).toFunctor ⋙ (P.record b).functor := rfl

/-- The transported mark factors through the image of the original mark and the model
comparison cell. -/
theorem mark_formula {a b : U} (τ : a ⟶ b) :
    P.localRecords.mark τ = (P.model b).functor.mapIso (R.mark τ) ≪≫
      (P.modelReading.naturality τ).app (R.input a) := rfl

/-- The comparison of the selected endpoint functors is the actual
β transported between the two systems of names. -/
theorem boundary_formula {a b : U} (τ : a ⟶ b) (x : P.records a) :
    (P.localRecords.endpoint.naturality τ).app x =
      (P.model b).functor.mapIso ((R.endpoint.app b).mapIso
        ((P.recordAssembly.naturality τ).app x) ≪≫
          (R.endpoint.naturality τ).app ((P.record a).inverse.obj x)) ≪≫
        (P.modelReading.naturality τ).app ((R.endpoint.app a).obj
          ((P.record a).inverse.obj x)) := rfl

/-- The square of endpoint identifications used as arguments in (20.2a). Composing
with the given comparison of inputs exposes the comparison of endpoints and the
transported identification. -/
theorem carryIso_mark {a b : U} (τ : a ⟶ b) (c : R.changes.obj ⟨a⟩)
    (α : (R.endpoint.app a).obj c ≅ R.input a) :
    (R.carryIso τ c α).hom ≫ (R.mark τ).hom =
      ((R.endpoint.naturality τ).app c).hom ≫ (R.models.map τ.toLoc).toFunctor.map α.hom := by
  change ((R.endpoint.naturality τ).hom.app c ≫
    (R.models.map τ.toLoc).toFunctor.map α.hom ≫ (R.mark τ).inv) ≫ (R.mark τ).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.app_hom]

/-- Equality of the marked transport with the result of applying the
original transport to the assembled candidate. Both the model comparison
at the input and the one at the selected endpoint enter this equation. -/
theorem carry_mark {a b : U} (τ : a ⟶ b) (x : P.Fixed a) :
    P.localRecords.carryIso τ x.fst x.iso =
      ((P.readFixed b).obj ((R.carry τ).obj ((P.assembleFixed a).obj x))).iso := by
  let y := (P.assembleFixed a).obj x
  have h : (P.model a).functor.map y.iso.hom = x.iso.hom :=
    (Marked.assemble_mark (P.record a) (P.model a) (R.endpoint.app a) (R.input a) x).1
  have n := (P.modelReading.naturality τ).hom.naturality y.iso.hom
  change (P.model b).functor.map ((R.models.map τ.toLoc).toFunctor.map y.iso.hom) ≫
      (P.modelReading.naturality τ).hom.app (R.input a) =
    (P.modelReading.naturality τ).hom.app ((R.endpoint.app a).obj ((P.record a).inverse.obj x.fst)) ≫
      (P.localRecords.models.map τ.toLoc).toFunctor.map ((P.model a).functor.map y.iso.hom) at n
  rw [h] at n
  change _ = ((Marked.reading (P.record b) (P.model b) (R.endpoint.app b) (R.input b)).obj
    ((R.carry τ).obj y)).iso
  rw [Marked.mark,R.carry_obj_iso]
  apply Iso.ext
  apply (cancel_mono (P.localRecords.mark τ).hom).mp
  have m := congrArg (P.model b).functor.map (carryIso_mark (R := R) τ y.fst y.iso)
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,Iso.app_hom] at m
  rw [carryIso_mark,boundary_formula,mark_formula]
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.app_hom,
    CategoryTheory.Functor.map_comp,Category.assoc]
  rw [← n, reassoc_of% m]
  rfl

end Presentation

end SHIGURE.Reconstruction.Relative
