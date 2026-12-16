import Formal.SHIGURE.Part4.Ariadne.ScopeRelative
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # The scoped relative differentials in Definition 11.4

## Implementation notes

The map in degree zero uses the inverse image in (11.4). It imposes
no vanishing at a free vertex solely because the vertex touches a
forbidden edge. The final map is the same relative differential for
every permission set.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}

namespace Layout
variable (L : Layout K) (R : Selection p q X) (S : Set L.Candidate)

/-- The first differential with the codomain restricted by (11.4). -/
def d0 : L.C0 R S →+ L.C1 R S where
  toFun b := ⟨R.d0 b.val, b.property.2⟩
  map_zero' := Subtype.ext (map_zero R.d0)
  map_add' b c := Subtype.ext (map_add R.d0 b.val c.val)

/-- Forget the edge constraints when mapping into relative face cochains. -/
def d1 : L.C1 R S →+ L.C2 R where
  toFun a := L.P.rd1 R ⟨a.val, a.property.1⟩
  map_zero' := Subtype.ext (map_zero (R.d1 K))
  map_add' a b := Subtype.ext (map_add (R.d1 K) a.val b.val)

/-- The final differential is independent of the permission set. -/
abbrev d2 : L.C2 R →+ L.C3 R := L.P.rd2 R

/-- Forgetting the permission set recovers the original vertex differential. -/
theorem d0_val (b : L.C0 R S) : (L.d0 R S b).val = R.d0 b.val := rfl

/-- No projection is needed on the values of the edge differential. -/
theorem d1_val (h : L.C1 R S) : (L.d1 R S h).val = R.d1 K h.val := rfl

/-- The final differential retains the original three-cell coordinates. -/
theorem d2_val (c : L.C2 R) : (L.d2 R c).val = R.d2 K c.val := rfl

variable {R} (H : Frame K R)

include H in
/-- The first scoped complex identity. -/
theorem d1_d0 (b : L.C0 R S) : L.d1 R S (L.d0 R S b) = 0 :=
  Subtype.ext (H.d1_d0 b.val)

include H in
/-- The second scoped complex identity. -/
theorem d2_d1 (h : L.C1 R S) : L.d2 R (L.d1 R S h) = 0 :=
  Subtype.ext (H.d2_d1 h.val)

/-- The scoped equation is exactly the ambient equation on admissible cochains. -/
theorem equation_iff (e : L.P.Fixed H) (h : L.C1 R S) :
    L.d1 R S h = -L.P.defect H e ↔ R.d1 K h.val = -H.delta :=
  ⟨fun a => congrArg Subtype.val a, fun a => Subtype.ext a⟩

end Layout
end SHIGURE.Ariadne
