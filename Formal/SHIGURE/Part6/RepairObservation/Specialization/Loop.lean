import Formal.SHIGURE.Part6.RepairObservation.Specialization.Ring
import Formal.SHIGURE.Part6.RepairObservation.Regular.Equations

/-! # The one-vertex network of Example 21.14

## Implementation notes

The quiver has two named loops. The fixed part contains just the first
loop and the unique vertex. The other loop is the sole selected candidate.
The face compares the two orders of traversal. The primitive matrices
live on the indicated affine base and have size one in state coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.Specialization
open Matrix Regular Quiver

/-- One vertex and two loops, with false denoting a and true denoting e. -/
scoped instance loops : Quiver.{0} Unit := ⟨fun _ _ => Bool⟩

/-- The two names admit finite enumeration. -/
scoped instance names (i j : Unit) : Fintype (i ⟶ j) := inferInstanceAs (Fintype Bool)

/-- Equality of names is decidable. -/
scoped instance equalNames (i j : Unit) : DecidableEq (i ⟶ j) := inferInstanceAs (DecidableEq Bool)

/-- The named fixed loop. -/
def fixed : Edge Unit := ⟨(), (), false⟩

/-- The named loop admitting repair. -/
def movable : Edge Unit := ⟨(), (), true⟩

/-- The face from ea to ae, with no further relations. -/
def cells : Cells.{0,0,0,0} Unit where
  F := Unit
  src _ := ()
  tgt _ := ()
  left _ := (Path.nil.cons true : Path () ()).cons false
  right _ := (Path.nil.cons false : Path () ()).cons true
  G := Empty
  start := Empty.elim
  finish := Empty.elim
  initial g := nomatch g
  final g := nomatch g
  upper g := nomatch g
  lower g := nomatch g

/-- The unique vertex and a are fixed, and e is the sole candidate. -/
def layout : Layout cells where
  P := {
    vertices := Set.univ
    edges := {fixed}
    faces := ∅
    triples := ∅
    edge _ _ := ⟨trivial, trivial⟩
    face _ h := False.elim h
    triple _ h := False.elim h }
  candidates := {movable}
  outside e he := by
    obtain rfl : e = movable := he
    exact fun h => Bool.noConfusion (congrArg (fun d : Edge Unit => (d.2.2 : Bool))
      (show movable = fixed from h))

/-- All four generating sets are finite. -/
theorem finite_cells : cells.IsFinite where
  vertices := inferInstance
  edges := inferInstance
  faces := inferInstanceAs (Finite Unit)
  triples := inferInstanceAs (Finite Empty)

/-- The selected scope has exactly the movable loop as its only edge. -/
theorem enabled_iff (e : Edge Unit) : e ∈ enabled layout Set.univ ↔ e = movable := by
  constructor
  · rintro (h | ⟨c,_,rfl⟩)
    · rcases e with ⟨⟨⟩,⟨⟩,(b : Bool)⟩
      cases b
      · exact (h.1 rfl).elim
      · rfl
    · exact c.property
  · rintro rfl
    exact .inr ⟨⟨movable,rfl⟩, trivial, rfl⟩

/-- The selector is computable directly on the two names. -/
scoped instance enableTest : DecidablePred (· ∈ enabled layout Set.univ) :=
  fun e => decidable_of_iff (e = movable) (enabled_iff e).symm

/-- The only permitted coordinate for the numerical answer. -/
def column : Columns Unit layout Set.univ :=
  (⟨movable,(enabled_iff movable).mpr rfl⟩,())

/-- The permitted column occurs exactly once. -/
theorem column_unique (c : Columns Unit layout Set.univ) : c = column :=
  Prod.ext (Subtype.ext ((enabled_iff _).mp c.1.property)) (Subsingleton.elim _ _)

variable (k : Type*) [Field k]

/-- The regular family with fixed multiplier 1 - t, identity reference
on the movable loop, comparison shift v and the single query t uᵥ(0). -/
def family : Data (Base k) Empty Unit Unit Unit cells where
  forward e := Matrix.of fun _ _ => if (e.2.2 : Bool) then 1 else 1 - parameter k
  backward e := Matrix.of fun _ _ => if (e.2.2 : Bool) then 1 else inverse k
  left e := by
    ext i j
    cases i
    cases j
    cases (e.2.2 : Bool) <;>
      simp [mul_apply, mul_comm (inverse k), inverse_spec]
  right e := by
    ext i j
    cases i
    cases j
    cases (e.2.2 : Bool) <;> simp [mul_apply, inverse_spec]
  t₀ := 0
  T := 0
  c₀ := 0
  C _ := 1
  known := 0
  value := 0
  probe _ := .scale (parameter k) (.face () 0 (LinearMap.proj ()))

end SHIGURE.Ariadne.Specialization
