import Formal.SHIGURE.Part7.LocalReconstruction.GraphExamples
import Formal.SHIGURE.Part7.LocalReconstruction.FixedReconstruction

/-! # Concrete tests of the local conditions and the fixed-data restriction

## Implementation notes

Use the same two-point carrier for every test. One pair changes an actual
sequent while keeping both graph conditions. Removing a single graph
output then breaks validity without affecting restriction compatibility.
A collapse survives reconstruction, but is excluded when the whole
signature is fixed.
-/

namespace SHIGURE.Reconstruction.GraphExamples

open CategoryTheory

/-- A term whose output is observable at either element. -/
def term : Term signature [()] () := .app (.total ()) (fun i => .var i)

/-- A particular assignment on which the two domain tests differ. -/
def input : Assignment (data false).carrier [()] := Assignment.cons true Assignment.empty

/-- Both the value and the exclusion of the wrong value are direct evaluations. -/
theorem term_test :
    Primitive.evaluates (Primitive.read (data false)) term input true ∧
    ¬ Primitive.evaluates (Primitive.read (data false)) term input false := by
  constructor
  · exact ⟨input, fun _ => rfl, ((data false).graph_total_iff _ _ _).mpr rfl⟩
  · rintro ⟨y, h, hbad⟩
    exact (Ne.symm Bool.false_ne_true) ((show true = y.head from h .here).trans
      (((data false).graph_total_iff _ _ _).mp hbad))

/-- Ask for the partial identity to be everywhere defined. -/
def defined : Atomic signature [()] := .domain () (fun i => i)

/-- The larger structure satisfies this extra sequent, the smaller one refutes it. -/
def totalLaw : Law signature := ⟨[()], .truth, .atom defined⟩

/-- A genuine positive and negative domain entry, also at the atomic and formula levels. -/
theorem domain_test :
    input ∈ Primitive.domain (Primitive.read (data true)) () ∧
    input ∉ Primitive.domain (Primitive.read (data false)) () ∧
    Primitive.atom (Primitive.read (data true)) defined input ∧
    ¬ Primitive.atom (Primitive.read (data false)) defined input ∧
    Primitive.holds (Primitive.read (data true)) (.atom defined) input ∧
    ¬ Primitive.holds (Primitive.read (data false)) (.atom defined) input := by
  have h : ¬ (false = true ∨ true = false) :=
    fun e => e.elim Bool.false_ne_true (Ne.symm Bool.false_ne_true)
  exact ⟨.inl rfl, h, .inl rfl, h, .inl rfl, h⟩

/-- The changed relation and partial graph are both detected. -/
theorem membership_test :
    input ∈ Primitive.relation (Primitive.read (data true)) () ∧
    input ∉ Primitive.relation (Primitive.read (data false)) () ∧
    Primitive.graph (Primitive.read (data true)) (.partialOp ()) input true ∧
    ¬ Primitive.graph (Primitive.read (data false)) (.partialOp ()) input true := by
  refine ⟨.inl rfl, domain_test.2.1, ?_, ?_⟩
  · exact ((data true).graph_partial_iff _ _ _).mpr ⟨.inl rfl, rfl⟩
  · intro h
    obtain ⟨hx, _⟩ := ((data false).graph_partial_iff _ _ _).mp h
    exact domain_test.2.1 hx

/-- Both genuine structures are valid. The extra Law distinguishes the two local objects. -/
theorem sequent_test :
    Primitive.Valid (Primitive.read (data false)) ∧
    Primitive.satisfies (Primitive.read (data true)) totalLaw ∧
    ¬ Primitive.satisfies (Primitive.read (data false)) totalLaw :=
  ⟨Primitive.valid_read _, fun _ _ => .inl rfl, fun h => domain_test.2.2.2.2.2 (h input trivial)⟩

/-- Omit the output for the true input in the unary graph only. -/
def damaged : Primitive (σ := signature) (data false).carrier :=
  Tables.read fun s => match s with
  | .total _ x y => ULift.up (x.head = false ∧ x.head = y)
  | .constant _ h _ => nomatch h
  | .domain p x => (Primitive.read (data false)).value (.domain p x)
  | .relation r x => (Primitive.read (data false)).value (.relation r x)
  | .partialOp p x y => (Primitive.read (data false)).value (.partialOp p x y)
  | .quantity q x => (Primitive.read (data false)).value (.quantity q x)

/-- Compatible finite tables may fail the first condition. -/
theorem damaged_invalid : ¬ Primitive.Valid damaged := by
  intro h
  obtain ⟨_, e⟩ := (h.total ()).2 input
  exact (Ne.symm Bool.false_ne_true) e.1

/-- An actual noninvertible arrow of the model category. -/
def collapsing : model false ⟶ model true := ObjectProperty.homMk collapse

/-- Its two graph entries are recovered, and it is the unique extension of that local map. -/
theorem collapse_extension :
    (LocalModel.readHom collapsing).table.graph () false false ∧
    (LocalModel.readHom collapsing).table.graph () true false ∧
    ∃! f : model false ⟶ model true, LocalModel.readHom f = LocalModel.readHom collapsing :=
  ⟨rfl, rfl, LocalModel.extension _⟩

/-- The reverse identity fails the domain test even as a candidate local arrow. -/
theorem reverse_local_fails :
    ¬ ∃ f : LocalModel.read (model true) ⟶ LocalModel.read (model false),
      ∀ x, f.table.apply () x = x := by
  rintro ⟨f, h⟩
  obtain ⟨g, rfl, _⟩ := LocalModel.extension f
  exact reverse_identity_fails ⟨g.hom, fun x => (LocalModel.readHom_apply g () x).symm.trans (h x)⟩

/-- Fix all the names in the larger of the two models. -/
def names : Subsignature signature signature :=
  ⟨SignatureNames.identity _, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e,
    fun _ _ e => e, fun _ _ e => e⟩

/-- The selected slots reconstruct the exact fixed structure even on dependent carriers. -/
def fixedModel : FixedModel theory names (names.val.restrict (data true)) := ⟨model true, rfl⟩

/-- Even though the constant map preserves the signature, it cannot change a fixed element. -/
def constant : model true ⟶ model true :=
  ObjectProperty.homMk (show StructureMap (data true) (data true) from
    { onSort := fun _ _ => false
      total_comm := fun _ _ => rfl
      relation_mem := fun _ _ _ => .inl rfl
      partial_mem := fun _ _ _ => .inl rfl
      partial_comm := fun _ _ => rfl
      quantity_comm := fun _ _ => rfl })

/-- The diagonal lifts, whereas the valid constant graph has no such lift. -/
theorem fixed_test :
    (∃ f : Fixed.read fixedModel ⟶ Fixed.read fixedModel,
      f.arrow = LocalModel.readHom (𝟙 (model true))) ∧
    ¬ ∃ f : Fixed.read fixedModel ⟶ Fixed.read fixedModel,
      f.arrow = LocalModel.readHom constant := by
  refine ⟨⟨Fixed.readHom (𝟙 fixedModel), rfl⟩, ?_⟩
  rintro ⟨f, e⟩
  have h := f.fixes () true
  rw [e, LocalModel.readHom_apply] at h
  exact Bool.false_ne_true h

end SHIGURE.Reconstruction.GraphExamples
