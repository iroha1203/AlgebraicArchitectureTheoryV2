import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.FixedReconstruction
import Formal.SHIGURE.Part1.LensCoordinates
import Formal.SHIGURE.Part1.LensFixed

/-! # Reading lenses, their three Laws and all comparisons (Example 22.3)

## Implementation notes

The two sorts and two symbols are those of Example 1.6, and the comparison
category is the independently defined category of Chapter 2. A reference
view is needed only for product coordinates. It is neither supplied to
the reading functor nor required for recovering an arbitrary lens.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.LensTables

open CategoryTheory

/-- Local data for the whole two-sorted lens theory. -/
abbrev Tables := LocalModel Chapter1.Lens.theory.{u}

/-- The actual reading of a total lens. -/
def read (L : Lens.{u}) : Tables.{u} := LocalModel.read L.toModel

/-- Recover the two maps and the equations using only local evaluation. -/
def recover (a : Tables.{u}) : Lens.{u} := Lens.ofModel a.assemble

/-- Example 22.3. This is an isomorphism with the independently defined lens category. -/
def modelIso : Cat.of Lens.{u} ≅ Cat.of Tables.{u} :=
  Lens.modelIso ≪≫ LocalModel.modelIso _

/-- Local data return every lens, with the original carriers. -/
theorem recover_read (L : Lens.{u}) : recover (read L) = L := by
  rw [recover, read, LocalModel.assemble_read, Lens.ofModel_toModel]

/-- Every compatible set of tables satisfying the three Laws is reached. -/
theorem read_recover (a : Tables.{u}) : read (recover a) = a := by
  rw [read, recover, Lens.toModel_ofModel, LocalModel.read_assemble]

/-- The graph entry in an arbitrary local object is the recovered view. -/
theorem get_iff (a : Tables.{u}) (x : a.carrier .source) (v : a.carrier .view) :
    Primitive.graph a.tables (.total .get) (Assignment.cons x Assignment.empty) v ↔
      (recover a).get x = v :=
  (Primitive.graph_assemble _ a.valid _ _ _).trans (Structure.graph_total_iff _ _ _ _)

/-- The second graph is the entire update operation at all pairs of inputs. -/
theorem put_iff (a : Tables.{u}) (x y : a.carrier .source) (v : a.carrier .view) :
    Primitive.graph a.tables (.total .put)
      (Assignment.cons x (Assignment.cons v Assignment.empty)) y ↔ (recover a).put x v = y :=
  (Primitive.graph_assemble _ a.valid _ _ _).trans (Structure.graph_total_iff _ _ _ _)

/-- Each of the three syntactic tests is made on the primitive tables. -/
theorem laws (a : Tables.{u}) :
    Primitive.satisfies a.tables (Chapter1.Lens.law .getPut) ∧
    Primitive.satisfies a.tables (Chapter1.Lens.law .putGet) ∧
    Primitive.satisfies a.tables (Chapter1.Lens.law .putPut) :=
  ⟨a.laws .getPut, a.laws .putGet, a.laws .putPut⟩

/-- Keeping the old state for every update is valid graph data but violates the Laws. -/
theorem unchanged_fails :
    Primitive.Valid (Primitive.read Chapter1.Lens.unchangedPut) ∧
    ¬ ∀ n, Primitive.satisfies (Primitive.read Chapter1.Lens.unchangedPut) (Chapter1.Lens.law n) :=
  ⟨Primitive.valid_read _, fun h => Chapter1.Lens.unchangedPut_not_model
    (fun n => (Primitive.satisfies_read _ _).mp (h n))⟩

/-- Example 22.3 recovers both components of every map, without requiring either to be invertible. -/
def homEquiv (L M : Lens.{u}) : (L ⟶ M) ≃ (read L ⟶ read M) :=
  (Lens.modelHomEquiv L M).trans (LocalModel.homEquiv L.toModel M.toModel)

/-- The state and view functions on the local side are precisely the two original maps. -/
theorem map_components {L M : Lens.{u}} (f : L ⟶ M) :
    (∀ x, (homEquiv L M f).table.apply .source x = f.state x) ∧
    (∀ v, (homEquiv L M f).table.apply .view v = f.view v) :=
  ⟨fun x => (LocalModel.readHom_apply (Lens.toModelHom f) .source x).trans
    (Lens.toModelHom_source_apply f x),
   fun v => (LocalModel.readHom_apply (Lens.toModelHom f) .view v).trans
    (Lens.toModelHom_view_apply f v)⟩

/-- In the fiber over V, use exactly the fixed view data from Theorem 2.9. -/
def fixedIso (V : Type u) : Cat.of (Lens.Fixed V) ≅
    Cat.of (Fixed Chapter1.Lens.theory Lens.Fixed.viewInclusion (Lens.Fixed.viewData V)) :=
  Lens.Fixed.modelIso V ≪≫ Fixed.modelIso _ _ _

/-- Even when the view type is fixed the full Hom is read, including noninjective state maps. -/
def fixedHomEquiv {V : Type u} (A B : Lens.Fixed V) :
    (A ⟶ B) ≃ (Fixed.read (Lens.Fixed.toFixedModel A) ⟶ Fixed.read (Lens.Fixed.toFixedModel B)) :=
  (Lens.Fixed.modelHomEquiv A B).trans (Fixed.homEquiv _ _)

/-- A fixed-view comparison reads the state map of the actual fiber arrow. -/
theorem fixed_state {V : Type u} {A B : Lens.Fixed V} (f : A ⟶ B) (x : A.val.State) :
    (fixedHomEquiv A B f).arrow.table.apply .source x =
      (Functor.Fiber.fiberInclusion.map f).state x :=
  (map_components (Functor.Fiber.fiberInclusion.map f)).1 x

/-- A chosen view gives the exact fiber on the reconstructed lens. -/
def coordinates (a : Tables.{u}) (v₀ : a.carrier .view) :
    a.carrier .source ≃ a.carrier .view × {x : a.carrier .source // (recover a).get x = v₀} :=
  (recover a).coordinates v₀

/-- The three entries required by the forward and inverse product formulas are actual table slots. -/
theorem coordinate_graphs (a : Tables.{u}) (v₀ : a.carrier .view) (x : a.carrier .source)
    (v : a.carrier .view) (c : (recover a).Complement v₀) :
    Primitive.graph a.tables (.total .get) (Assignment.cons x Assignment.empty)
      (coordinates a v₀ x).1 ∧
    Primitive.graph a.tables (.total .put) (Assignment.cons x (Assignment.cons v₀ Assignment.empty))
      (coordinates a v₀ x).2.val ∧
    Primitive.graph a.tables (.total .put) (Assignment.cons c.val (Assignment.cons v Assignment.empty))
      ((coordinates a v₀).symm (v, c)) :=
  ⟨(get_iff _ _ _).mpr rfl, (put_iff _ _ _ _).mpr rfl, (put_iff _ _ _ _).mpr rfl⟩

end SHIGURE.Reconstruction.LensTables
