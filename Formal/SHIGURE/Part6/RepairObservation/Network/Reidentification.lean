import Formal.SHIGURE.Part6.RepairObservation.Network.Solutions
import Formal.SHIGURE.Part4.Ariadne.RepairInverse

/-! # The full vertex action in Proposition 21.2

## Implementation notes

The linear action uses the differential computed at the origin. Transport
in (11.1) identifies it with the differential of the actual input. The functor
uses the same vertex array, including when its differential vanishes.
Zero and addition express the identity and the composition of arrows.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction
local notation "Ω" => F.Solutions L k lin C fixed aff S v
local notation "η" => F.solutionsEquiv L k lin same C fixed aff S v

local notation "Φ" => F.repairObjects L k lin same C fixed aff S v

/-- Proposition 21.2. The actual commuting squares are equivalent to
translation by the chosen vertex label. This is (11.1) on every edge. -/
theorem squares_iff (x y : Ω) (b : vertices L k lin S) :
    (∀ e : Edge V, (Φ x).op e ≫ (F.op v).act (b.val e.2.1) =
      (F.op v).act (b.val e.1) ≫ (Φ y).op e) ↔
      value y = value x + vertexD L k lin S b := by
  refine ((F.op v).square_iff (value x).val (value y).val b.val).trans ?_
  rw [F.vertex_eq same v, Subtype.ext_iff]
  exact Iff.rfl

/-- Read the given solution and every vertex translation in the native
solution groupoid, before realizing the operations. -/
def native : Ω ⥤ Solution (F.frame v) L S where
  obj := η
  map {x y} f := {
    b := F.onVertices same L S v ⟨(label f).val, (label f).property⟩
    target := by
      apply Subtype.ext
      exact (congrArg Subtype.val (target f)).trans
        (congrArg (fun a : (F.op 0).C1 => (value x).val + a)
          (F.onVertices_d0 same L S v ⟨(label f).val, (label f).property⟩).symm)
  }
  map_id _ := Translation.ext (Subtype.ext rfl)
  map_comp f g := by
    apply Translation.ext
    apply Subtype.ext
    funext w
    exact add_comm ((label g).val w) ((label f).val w)

end SHIGURE.Ariadne.InputFamily
