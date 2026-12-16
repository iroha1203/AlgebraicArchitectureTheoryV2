import Formal.SHIGURE.Part4.Ariadne.RepairData
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finite.Sigma

/-! # The forbidden edge over the field of three elements in Proposition 11.5a

## Implementation notes

The upper category has one object with all translations as arrows.
Its projection forgets the translation, so the projection kernel is
the entire translation group. Both vertices are fixed but the edge
is outside that part. It is frozen by the empty permission set.
-/

noncomputable section
namespace SHIGURE.Ariadne.ThreeExample
open CategoryTheory

/-- The two different vertices of the example. -/
inductive Vertex where
  /-- The source of the forbidden edge. -/
  | p
  /-- The target, where coordinates will move. -/
  | q

/-- The single edge directed from the source to the target. -/
inductive Link : Vertex → Vertex → Type where
  /-- The name of the edge. -/
  | e : Link .p .q

/-- The quiver has no other generators. -/
instance quiver : Quiver.{0} Vertex where
  Hom := Link

/-- The distinguished edge as a dependent triple. -/
def edge : Edge Vertex := ⟨.p, .q, Link.e⟩

/-- There is no unstated second edge. -/
theorem only_edge (e : Edge Vertex) : e = edge := by
  rcases e with ⟨x, y, a⟩
  change Link x y at a
  cases a
  rfl

/-- There are no faces or three-cells. -/
def cells : Cells.{0,0,0,0} Vertex where
  F := Empty
  src f := f.elim
  tgt f := f.elim
  left f := f.elim
  right f := f.elim
  G := Empty
  start g := g.elim
  finish g := g.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- Finiteness in the precise sense of Setting 11.1. -/
theorem finite : cells.IsFinite where
  vertices := Finite.of_surjective (fun b : Bool => if b then Vertex.p else Vertex.q)
    (by rintro (_ | _); exact ⟨true, rfl⟩; exact ⟨false, rfl⟩)
  edges := Finite.of_surjective (fun _ : Unit => edge) (fun e => ⟨(), (only_edge e).symm⟩)
  faces := inferInstanceAs (Finite Empty)
  triples := inferInstanceAs (Finite Empty)

/-- The two vertices are fixed and the single edge is a candidate. -/
def layout : Layout cells where
  P := {
    vertices := Set.univ
    edges := ∅
    faces := ∅
    triples := ∅
    edge _ h := False.elim h
    face _ h := False.elim h
    triple _ h := False.elim h
  }
  candidates := Set.univ
  outside _ _ h := False.elim h

/-- The sole candidate. -/
def candidate : layout.Candidate := ⟨edge, trivial⟩

/-- Composition of arrows is addition of translation parameters. -/
abbrev Translations := Multiplicative (ZMod 3)

/-- The projection which forgets the translation parameter. -/
def forget : SingleObj Translations ⥤ SingleObj Translations :=
  (Functor.const _).obj (SingleObj.star Translations)

/-- Identity operations and lifts give the prescribed original and reference edge. -/
def selection : Selection forget (𝟭 _) (fun _ : Vertex => SingleObj.star Translations) where
  original _ := 𝟙 _
  strong _ := Strong.iso _ (Iso.refl _)
  projected _ := Strong.iso _ (Iso.refl _)
  core _ := 1
  lift _ := 1
  over _ := map_one _
  comm _ := ⟨⟨fun a b => arrow_injective (@mul_comm Translations _ (arrow a) (arrow b))⟩⟩

end SHIGURE.Ariadne.ThreeExample
