import Formal.SHIGURE.Part3.SemanticChanges.NativeStageOperands
import Formal.SHIGURE.Part3.SemanticChanges.NativeStageReadings
import Formal.SHIGURE.Part3.SemanticChanges.OriginalProgramAlgebra

/-!
# Native operations of the original program algebra

The head of an application receives its ordered argument family and its
actual primitive span. Forming a strict binding extends the assignment with
the value of its initializer. Positive connectives operate on sets of native
assignments, so the disjunct or bound witness may vary across a family.
Only the completed calculation is read through the actual input comparison.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm

variable {T : Theory.{u}} (B : Model T) {Γ Δ : List T.signature.SortType}
variable {s a : T.signature.SortType} {X Y V : Type u}

/-- Extend the input of a strict body by a value family of its initializer. -/
def nativeBind (init : StageValue (Assignment B.obj.carrier Γ) (B.obj.carrier a))
    (body : StageValue (Assignment B.obj.carrier (a :: Γ)) (B.obj.carrier s)) :
    StageValue (Assignment B.obj.carrier Γ) (B.obj.carrier s) where
  holds x y := ∃ v, init.holds x v ∧ body.holds (↾fun z => Assignment.cons (v z) (x z)) y
  restrict h k := by
    obtain ⟨v, hv, hy⟩ := h
    exact ⟨k ≫ v, init.restrict hv k, body.restrict hy k⟩
  functional h h' := by
    obtain ⟨v, hv, hy⟩ := h
    obtain ⟨v', hv', hy'⟩ := h'
    obtain rfl := init.functional hv hv'
    exact body.functional hy hy'

/-- Evaluate a completed native graph along the actual assignment map. -/
def onAssignments (f : X ⟶ Y) (g : StageValue Y V) : StageValue X V where
  holds x y := g.holds (x ≫ f) y
  restrict h k := by simpa only [Category.assoc] using g.restrict h k
  functional := fun h k => g.functional h k

/-- A set of satisfying assignments is read pointwise on any actual input. -/
def onFamilies (f : X ⟶ Y) (p : Set Y) : Sieve X where
  arrows _ x := ∀ z, f (x z) ∈ p
  downward_closed h k z := h (k z)

/-- Read the two original legs of a native primitive span at an assignment and an output. -/
def nativeSpan {A C : Type u} (g : AmbientPartial A C) (x : A) (y : C) : Prop :=
  ∃ v : (g.dom : Type u), g.dom.arrow v = x ∧ g.val v = y

/-- Assignments on an actual profile commute with its indicated word presentation. -/
structure OriginalContext (Γ : List T.signature.SortType) (X : Type u)
    (word : orderedCarrierWord (rule T) (Γ.map B.obj.carrier) ⟶ X) where
  /-- The native assignment determined by an element of the actual input. -/
  assignment : X ⟶ Assignment B.obj.carrier Γ
  /-- The comparison reads all positions of the presented native word. -/
  ordered : word ≫ assignment = orderedInputPresentation (rule T) Γ B.obj.carrier

/-- The Set instance of the open interpretation rules of Setting 7.1. Primitive
cuts and atomic tests use the actual span or mono received at that syntax node. -/
def originalAlgebra : OriginalProgram.Algebra (rule T) B where
  Val Γ s := StageValue (Assignment B.obj.carrier Γ) (B.obj.carrier s)
  Pred Γ := Set (Assignment B.obj.carrier Γ)
  HeadContext Γ Δ := StageValue (Assignment B.obj.carrier Γ) (Assignment B.obj.carrier Δ)
  PositionContext Γ Δ := Assignment B.obj.carrier Γ ⟶ Assignment B.obj.carrier Δ
  var i := StageValue.ofTotal (↾fun xs => xs i)
  args ts := stageOperands B (fun i => ts i)
  cut _ args span := args.comp (StageValue.ofAmbient span)
  strictBind := nativeBind B
  positions ρ := ↾fun xs => xs.pull (@ρ)
  equality i j := {xs | xs i = xs j}
  testMono _ inputs m := {xs | inputs xs ∈ Set.range m.arrow}
  testGraph _ inputs out span := {xs | nativeSpan span (inputs xs) (xs out)}
  truth _ := Set.univ
  falsehood _ := ∅
  conjunction p q := p ∩ q
  disjunction p q := p ∪ q
  existsVar _ p := {xs | ∃ v, Assignment.cons v xs ∈ p}
  Context Γ X w _ := OriginalContext B Γ X w
  target _Γ := ⟨𝟙 _, Category.comp_id _⟩
  observeVal c v := some (onAssignments c.assignment v)
  observePred c p := some (onFamilies c.assignment p)

end SHIGURE.SemanticChanges.NativeCartesian
