import Formal.SHIGURE.Part6.RepairObservation.Network.Input

/-! # Common path corrections in Construction 21.1

## Implementation notes

Only transport on single edges is required to agree between selections.
Induction on typed paths yields equality of their correction terms.
This identifies the degree-one maps before a scope is chosen.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} [Zero P] (F : InputFamily P K p q X)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)

include same

/-- Construction 21.1. Every actual path correction is independent of the input. -/
theorem correction_eq (v : P) (h : (F.op 0).C1) {x y : V} (w : Path x y) :
    (F.op v).T h w = (F.op 0).T h w := by
  induction w with
  | nil => rfl
  | @cons y z w e ih =>
    exact congrArg (fun u : (F.op 0).A z => u + h ⟨y,z,e⟩)
      ((same v ⟨y,z,e⟩ ((F.op v).T h w)).trans
        (congrArg ((F.op 0).edgeRho ⟨y,z,e⟩) ih))

/-- The differential computed at the origin applies to every input. -/
theorem edge_eq (v : P) (h : (F.op 0).C1) :
    (F.op v).d1 K h = (F.op 0).d1 K h := by
  funext f
  exact congrArg₂ (fun u z : (F.op 0).A (K.tgt f) => u - z)
    (F.correction_eq same v h (K.left f)) (F.correction_eq same v h (K.right f))

end SHIGURE.Ariadne.InputFamily
