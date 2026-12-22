import Formal.SHIGURE.Part7.LocalReconstruction.CoverageExamples
import Formal.SHIGURE.Part7.LocalReconstruction.CoverageFixed
import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Comparison records and the two directions of an identification (§19.6)

Take a two-element model with a true nullary predicate. The exchange is
an actual model automorphism. Recording the identity in one direction
and the exchange in the other fails the inverse test although both
arrows individually obey every preservation condition.

## Implementation notes

All permutations preserve this nullary relation, so the inverse test of Definition
8.11 can fail independently of preservation. A singleton carrier would make the two
inverse conditions automatic.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Coverage.ComparisonExamples

open CategoryTheory

/-- Use the signature of §19.6 with no extra conditions on its relation. -/
abbrev theory : Theory.{0} := ⟨Example.signature, Empty, fun i => nomatch i⟩
/-- The true nullary relation has the original two-point frame as its carrier. -/
def model : Model theory := ⟨Example.point.model, fun i => nomatch i⟩
/-- The local object read from that actual Part 1 model. -/
abbrev L := LocalModel.read model
/-- A report can refer to any source and target point of the same sort. -/
abbrev Keys := GraphSlot L.carrier L.carrier

/-- Split an actual local comparison into single-pair reports. -/
def record (f : L ⟶ L) : Maps.Records Keys L L := Cover.singletons f.table.tables.value

/-- Every pair receives a report even when it lies outside the graph. -/
theorem covered (f : L ⟶ L) : Cover (record f) := Cover.singleton_cover _

/-- The source reports are exact observations of the specified morphism. -/
theorem fits (f : L ⟶ L) : Maps.Fits (record f) f := fun _ _ _ h => h.2

/-- Use the singleton cover to reduce an edge check to one action on the carrier. -/
theorem pair (f : L ⟶ L) (x y : Bool) :
    Maps.edge (record f) () x y ↔ f.table.apply () x = y :=
  ((fits f).graph_iff (covered f) () x y).trans (f.table.graph_iff _ _ _)

/-- Both truth values of the diagonal relation are observed. -/
theorem edge_test :
    Maps.edge (record (𝟙 L)) () false false ∧ ¬ Maps.edge (record (𝟙 L)) () false true := by
  rw [pair, pair, LocalModel.id_apply]
  exact ⟨rfl, Bool.false_ne_true⟩

/-- A one-entry assignment for the unique sort of the example. -/
def row (b : Bool) : Assignment L.carrier [()] := .cons b .empty

/-- Tuple preservation inspects the actual value at the single variable. -/
theorem tuple_test :
    Maps.related (record (𝟙 L)) (row false) (row false) ∧
      ¬ Maps.related (record (𝟙 L)) (row false) (row true) := by
  refine ⟨?_, fun h => edge_test.2 (h .here)⟩
  intro s i
  cases i with
  | here => exact edge_test.1
  | there j => exact nomatch j

/-- A covered graph whose entries all deny membership. -/
def nowhere : Maps.Records Keys L L :=
  Cover.singletons (fun _ : Keys => False)

/-- The totality condition can fail despite full coverage of every pair. -/
theorem comparison_test :
    Maps.Valid (record (𝟙 L)) ∧ (Cover nowhere ∧ ¬ Maps.Valid nowhere) := by
  refine ⟨(fits _).valid (covered _), Cover.singleton_cover _, ?_⟩
  intro h
  obtain ⟨_, _, _, e⟩ := (h.total ()).2 false
  exact Eq.mpr e trivial

/-- A false graph bit at a diagonal pair obstructs realization by the identity. -/
theorem fits_test :
    Maps.Fits (record (𝟙 L)) (𝟙 L) ∧ ¬ Maps.Fits nowhere (𝟙 L) :=
  ⟨fits _, fun h => comparison_test.2.2 (h.valid comparison_test.2.1)⟩

/-- With no relation of positive arity, Boolean exchange preserves the nullary predicate. -/
def exchange : L ⟶ L where
  table := MapTable.read fun _ => Bool.not
  operation o := by cases o <;> contradiction
  relation _ _ h := h
  domain p := nomatch p

/-- A single fixed vertex suffices to test both inverse equations. -/
abbrev family : Discrete Unit ⥤ LocalModel theory := (Functor.const _).obj L

/-- Record two real arrows, independently of the inverse condition. -/
def identification (f : L ⟶ L) : Fixed.Gluing Keys Keys family family where
  forward _ := record (𝟙 L)
  backward _ := record f
  covered _ := covered _
  coveredInv _ := covered _

/-- Recording both identity graphs yields the natural identity identification. -/
theorem identity_fits : (identification (𝟙 L)).Fits (Iso.refl family) :=
  fun _ => ⟨fits _, fits _⟩

/-- Here the obstruction is precisely a two-step return to the wrong point. -/
theorem inverse_test :
    (identification (𝟙 L)).Valid ∧ Maps.Valid (record exchange) ∧
      ¬ (identification exchange).Valid := by
  refine ⟨identity_fits.valid, (fits _).valid (covered _), fun h => ?_⟩
  have he : Maps.edge (record exchange) () false true :=
    (pair exchange _ _).mpr (MapTable.apply_read _ _ _)
  exact Ne.symm Bool.false_ne_true (h.left ⟨()⟩ () false false true edge_test.1 he)

/-- In particular the natural identification cannot realize these records. -/
theorem identification_test :
    (identification (𝟙 L)).Fits (Iso.refl family) ∧
      ¬ (identification exchange).Fits (Iso.refl family) :=
  ⟨identity_fits, fun h => inverse_test.2.2 h.valid⟩

/-- A pair of vertices with a unique arrow for each ordered pair. -/
abbrev X := Codiscrete Bool
/-- The source at an input reports that very name as the prescribed object. -/
abbrev Vertices : Reports X (fun _ : X => X) := Cover.singletons id
/-- The vertex reports give a well-defined endpoint for each arrow. -/
theorem vertex_cover : Cover Vertices := Cover.singleton_cover _
/-- Arrow slots depend on the object table recovered from those reports. -/
abbrev EdgeKeys := GraphSlot (fun p : X × X => p.1 ⟶ p.2)
  (fun p => vertex_cover.tables.value p.1 ⟶ vertex_cover.tables.value p.2)

/-- Every Hom is a singleton. A negative report at its only pair destroys identity. -/
def diagram (b : Bool) : Fixed.Diagram X EdgeKeys X X where
  vertices := Vertices
  cover := vertex_cover
  edges := Cover.singletons fun _ : EdgeKeys => b = true
  complete := Cover.singleton_cover _

/-- At each potential image, the joined table reads back the prescribed bit. -/
theorem reported (b : Bool) {x y : X} (f : x ⟶ y)
    (g : (diagram b).cover.tables.value x ⟶ (diagram b).cover.tables.value y) :
    (diagram b).edge f g ↔ b = true :=
  iff_of_eq ((diagram b).complete.in_report ⟨(x,y),f,g⟩ _ trivial _ ⟨rfl,rfl⟩)

/-- The complete graph supports both compositions and identities exactly in the first case. -/
theorem diagram_test : (diagram true).Valid ∧ ¬ (diagram false).Valid := by
  refine ⟨⟨?_, fun x => (reported _ _ _).mpr rfl,
    fun _ _ _ _ _ _ => (reported _ _ _).mpr rfl⟩, fun h => ?_⟩
  · intro x y
    exact ⟨fun ⦃_ _ _⦄ _ _ => Subsingleton.elim (α := Unit) _ _,
      fun f => ⟨(), (reported true f _).mpr rfl⟩⟩
  · exact Bool.false_ne_true ((reported false _ _).mp (h.identity ⟨false⟩))

end SHIGURE.Reconstruction.Coverage.ComparisonExamples
