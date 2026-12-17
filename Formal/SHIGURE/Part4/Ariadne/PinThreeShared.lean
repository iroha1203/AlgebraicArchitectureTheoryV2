import Formal.SHIGURE.Part4.Ariadne.PinThreeValues

/-! # The shared presentation of the example in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Three
open AffineTower Quiver
variable (E I : Type)

/-- A single shared loop on a fixed vertex. -/
abbrev W := SingleObj Unit

/-- The common generators impose no law on z. -/
def sharedCells : Cells.{0,0,0,0} W where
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

/-- The sole loop of W is always allowed. -/
def common : Layout sharedCells where
  P := {
    vertices := Set.univ
    edges := ∅
    faces := ∅
    triples := ∅
    edge _ h := False.elim h
    face _ h := False.elim h
    triple _ h := False.elim h
  }
  candidates := ∅
  outside _ h := False.elim h

/-- The shared operation on z. -/
def ref : Edge W → (F ≃ᵃ[F] F) := fun _ => 1

/-- The literal embedding of the shared presentation into either region. -/
def region (b : Bool) :
    Region common ref (fun _ => 0) (layout E I b) (unit E I) (fun _ => 0) where
  map := { obj := fun _ => .base, map := fun _ => (loop E I .z).2.2 }
  face f := Empty.elim f
  law f := Empty.elim f
  ref _ := rfl
  fixed _ h := False.elim h
  candidate _ h := False.elim h

/-- The restriction functor retains the shared vertex and the actual z value. -/
def project (b allow : Bool) :=
  reading (layout E I b) (unit E I) (unit E I) (fun _ => 0)
    (align E I b) (scope E I b allow) (link (region E I b).map) (region E I b).map.obj

/-- The common vertex is unchanged and the shared operation reads z. -/
theorem project_value (b allow : Bool) (q : Obj E I b allow) :
    ((project E I b allow).obj q).value = fun _ => read E I b allow q (loop E I .z) :=
  rfl

end SHIGURE.Ariadne.Pin.Three
