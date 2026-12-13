import Formal.SHIGURE.Part3.ConstrainedChanges.NativeIdentityRecordTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChangeExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Mathlib.CategoryTheory.Groupoid.Basic

/-! # Fixed-identification dependent evaluation on a genuine native Law

The original integer structure has zero, addition, and the left-unit Law.
Every raw carrier square is available before testing that Law. A decoration
marks a state at the selected endpoint and transports it with the inverse
endpoint comparison. Evaluation applies the specified endpoint identification
to that mark. The same admitted zero map has evaluations one and minus one
at its identity and negation identifications, for either choice of endpoint.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.MarkedNativeExamples

open CategoryTheory Opposite SHIGURE.SemanticChanges PrimitiveRecords
open NativeExamples (theory)

/-- The native carrier display used before any Law is checked. -/
abbrev display := NativeIdentityRecords.display theory

/-- All untested source and target structures and all carrier maps between them. -/
abbrev Base := PrimitiveRecords.Base display display

/-- Read the selected primitive endpoint of an untested carrier square. -/
def rawEndpoint (side : EndpointChoice) : Base ⥤ Structure theory.signature :=
  match side with
  | .source => Core.inclusion _ ⋙ Comma.fst display display
  | .target => Core.inclusion _ ⋙ Comma.snd display display

/-- Read the unique actual sorted carrier of the original integer vocabulary. -/
def carrierAt : Structure theory.signature ⥤ Type where
  obj X := X.carrier ()
  map g := asHom (g.onSort ())
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A backwards raw comparison transports a marked state by its inverse endpoint map. -/
def points (side : EndpointChoice) : Baseᵒᵖ ⥤ Type :=
  (Groupoid.invEquivalence Base).inverse ⋙ rawEndpoint side ⋙ carrierAt

/-- Marks are original decorations on primitive carrier squares, rather than values added after admissibility. -/
def decorations (side : EndpointChoice) : NativeIdentityRecords.Decorations.{0,0,0} theory :=
  (points side ⋙ CategoryTheory.typeToCat).toPseudoFunctor'

/-- Recover the original marked state from an untested decorated record. -/
def mark (side : EndpointChoice) (x : PrimitiveRecords.Raw (decorations side)) :
    ((rawEndpoint side).obj x.of.base).carrier () := x.of.fiber.as

/-- Every original decoration comparison carries the marked state forwards by the same endpoint structure map. -/
theorem mark_comparison (side : EndpointChoice)
    {x y : PrimitiveRecords.Raw (decorations side)} (g : x ⟶ y) :
    ((rawEndpoint side).map g.iso.hom.base).onSort () (mark side x) = mark side y := by
  have backward : mark side x =
      ((rawEndpoint side).map (Groupoid.inv g.iso.hom.base)).onSort () (mark side y) :=
    Discrete.eq_of_hom g.iso.hom.fiber
  have transported := congrArg
    (fun z => ((rawEndpoint side).map g.iso.hom.base).onSort () z) backward
  have cancellation :
      (rawEndpoint side).map (Groupoid.inv g.iso.hom.base) ≫ (rawEndpoint side).map g.iso.hom.base =
        𝟙 ((rawEndpoint side).obj y.of.base) := by
    rw [← CategoryTheory.Functor.map_comp, Groupoid.inv_comp]
    exact (rawEndpoint side).map_id y.of.base
  have atMark := congrArg
    (fun h : (rawEndpoint side).obj y.of.base ⟶ (rawEndpoint side).obj y.of.base =>
      h.onSort () (mark side y)) cancellation
  exact transported.trans atMark

/-- The independent admissibility test retains the marked state and the original nontrivial native Law. -/
abbrev Admitted (side : EndpointChoice) :=
  NativeIdentityRecords.Admitted theory (decorations side) (fun _ => True)

/-- The actual fixed-theory change is read from the original raw primitive preservation proof. -/
abbrev readout (side : EndpointChoice) : Admitted side ⥤ ChangeGroupoid (Model theory) :=
  NativeIdentityRecords.readout theory (decorations side) (fun _ => True)

/-- Both selected endpoints are read from the same original model arrow. -/
abbrev endpoint (side : EndpointChoice) := readout side ⋙ side.functor (Model theory)

/-- The original lawful integer structure, with its independently checked left-unit Law. -/
def integerModel : Model theory :=
  ⟨NativeExamples.integers 0, (NativeExamples.lawful_iff 0).2 rfl⟩

/-- The fixed endpoint is the actual integer model in the original model groupoid. -/
def fixed : ModelGroupoid (Model theory) := ⟨integerModel⟩

/-- The actual readout endpoint has the very same original primitive structure, for either selected end. -/
private theorem endpoint_obj_eq_raw (side : EndpointChoice) (x : Admitted side) :
    ((endpoint side).obj x).of.obj = (rawEndpoint side).obj x.obj.of.base := by
  cases side <;> rfl

/-- Transport the original marked state through the proved equality of the whole actual endpoint structure. -/
def admittedMark (side : EndpointChoice) (x : Admitted side) :
    ((endpoint side).obj x).of.obj.carrier () :=
  cast (congrArg (fun X : Structure theory.signature => X.carrier ())
    (endpoint_obj_eq_raw side x).symm) (mark side x.obj)

/-- Every raw decoration comparison is retained by the lawful readout at its marked endpoint. -/
theorem admitted_mark_comparison (side : EndpointChoice) {x y : Admitted side} (g : x ⟶ y) :
    ((endpoint side).map g).iso.hom.hom.onSort () (admittedMark side x) = admittedMark side y := by
  cases side <;> simpa only [admittedMark, cast_eq] using mark_comparison _ g.hom

/-- Evaluate the original marked state at the complete specified endpoint identification. -/
def evaluation (side : EndpointChoice) : EndpointFiber (endpoint side) fixed ⥤ Discrete Int where
  obj x := ⟨x.iso.hom.iso.hom.hom.onSort () (admittedMark side x.fst)⟩
  map {x y} g := eqToHom (Discrete.ext (by
    have comm := endpointFiber_hom_condition (endpoint side) fixed g
    have atMark := congrArg
      (fun h : (endpoint side).obj x.fst ⟶ fixed =>
        h.iso.hom.hom.onSort () (admittedMark side x.fst)) comm
    change y.iso.hom.iso.hom.hom.onSort ()
      (((endpoint side).map g.fst).iso.hom.hom.onSort () (admittedMark side x.fst)) =
        x.iso.hom.iso.hom.hom.onSort () (admittedMark side x.fst) at atMark
    exact atMark.symm.trans (congrArg (fun z => y.iso.hom.iso.hom.hom.onSort () z)
      (admitted_mark_comparison side g.fst))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Allowed set for Construction 8.8. Testing for one after transporting the marked integer makes
acceptance sensitive to the endpoint identification. -/
def selected : Set Int := {z | z = 1}

/-- The raw zero state map has the original two integer structures before their Law proofs. -/
def zeroBase : Base :=
  ⟨⟨NativeExamples.integers 0, NativeExamples.integers 0, fun _ => asHom (fun (z : Int) => (0 : Int) * z)⟩⟩

/-- The marked one is stored in the original decoration, at either selected endpoint. -/
def rawZero (side : EndpointChoice) : PrimitiveRecords.Raw (decorations side) := by
  refine PrimitiveRecords.record (decorations side) zeroBase ?_
  cases side <;> change Discrete Int <;> exact ⟨(1 : Int)⟩

/-- The zero map passes the actual zero/addition preservation equations and the nontrivial left-unit Law. -/
def admittedZero (side : EndpointChoice) : Admitted side := by
  refine ⟨rawZero side, ?_⟩
  cases side <;>
    change (NativeExamples.record 0 0 (fun z => (0 : Int) * z)).admissible True <;>
    exact NativeExamples.multiple_admissible 0

/-- The selected endpoint of the same admitted zero map is the actual fixed integer model. -/
def identityIdentification (side : EndpointChoice) :
    (endpoint side).obj (admittedZero side) ≅ fixed := by
  cases side <;> change fixed ≅ fixed <;> exact Iso.refl fixed

/-- Negation is an independently constructed map of the original integer zero/addition model. -/
def negationMap : integerModel ⟶ integerModel := ObjectProperty.homMk
  { onSort := fun _ (z : Int) => -z
    total_comm := by
      intro f xs
      cases f with
      | false =>
          change -(0 : Int) = (0 : Int)
          exact @neg_zero Int _
      | true =>
          change Int.neg (Int.add (xs .here) (xs (.there .here))) =
            Int.add (Int.neg (xs .here)) (Int.neg (xs (.there .here)))
          exact @neg_add Int _ (xs .here) (xs (.there .here))
    relation_mem r := nomatch r
    partial_mem p := nomatch p
    partial_comm p := nomatch p
    quantity_comm q := nomatch q }

/-- Negation gives an actual nonidentity endpoint automorphism preserving the original Law. -/
def negationIso : integerModel ≅ integerModel where
  hom := negationMap
  inv := negationMap
  hom_inv_id := by
    apply Model.hom_ext
    intro s z
    change Int.neg (Int.neg z) = z
    exact @neg_neg Int _ z
  inv_hom_id := by
    apply Model.hom_ext
    intro s z
    change Int.neg (Int.neg z) = z
    exact @neg_neg Int _ z

/-- Change only the specified endpoint identification of the same original admitted record. -/
def negationIdentification (side : EndpointChoice) :
    (endpoint side).obj (admittedZero side) ≅ fixed :=
  identityIdentification side ≪≫ Core.isoMk negationIso

/-- The same record with identity identification evaluates its actual marked one to one. -/
theorem identity_evaluation (side : EndpointChoice) :
    ((evaluation side).obj (endpointFiberObj (endpoint side) fixed (admittedZero side)
      (identityIdentification side))).as = 1 := by cases side <;> rfl

/-- The same record with negation identification evaluates its actual marked one to minus one. -/
theorem negation_evaluation (side : EndpointChoice) :
    ((evaluation side).obj (endpointFiberObj (endpoint side) fixed (admittedZero side)
      (negationIdentification side))).as = -1 := by cases side <;> rfl

/-- The actual independently admitted record with identity identification satisfies Equation 8.1. -/
def accepted (side : EndpointChoice) : ConditionalFiber (endpoint side) fixed (evaluation side) selected :=
  conditionalFiberObj (endpoint side) fixed (evaluation side) selected
    (admittedZero side) (identityIdentification side) ⟨1, rfl⟩ (identity_evaluation side)

/-- Changing only its fixed identification rejects the same admitted zero map. -/
theorem negation_rejected (side : EndpointChoice) :
    ((evaluation side).obj (endpointFiberObj (endpoint side) fixed (admittedZero side)
      (negationIdentification side))).as ∉ selected := by
  rw [negation_evaluation]
  exact (by decide : (-1 : Int) ≠ 1)

/-- Source-fixed evaluation distinguishes the two identifications of the same lawful zero map. -/
theorem source_gate :
    ((evaluation .source).obj (endpointFiberObj (endpoint .source) fixed (admittedZero .source)
      (identityIdentification .source))).as = 1 ∧
    ((evaluation .source).obj (endpointFiberObj (endpoint .source) fixed (admittedZero .source)
      (negationIdentification .source))).as ∉ selected :=
  ⟨identity_evaluation .source, negation_rejected .source⟩

/-- Target-fixed evaluation distinguishes the two identifications of the same lawful zero map. -/
theorem target_gate :
    ((evaluation .target).obj (endpointFiberObj (endpoint .target) fixed (admittedZero .target)
      (identityIdentification .target))).as = 1 ∧
    ((evaluation .target).obj (endpointFiberObj (endpoint .target) fixed (admittedZero .target)
      (negationIdentification .target))).as ∉ selected :=
  ⟨identity_evaluation .target, negation_rejected .target⟩

/-- The actual original Law rejects an independently supplied nonzero zero-primitive. -/
theorem nonzero_primitive_rejected : ¬ theory.Holds (NativeExamples.integers 1) := by
  rw [NativeExamples.lawful_iff]
  decide

end SHIGURE.ConstrainedChanges.MarkedNativeExamples
