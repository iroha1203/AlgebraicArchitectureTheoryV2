import Formal.SHIGURE.Part4.Ariadne.ScopeFixed

/-! # Differentials of the relative complex of Construction 11.2

## Implementation notes

The three squares proved for arbitrary closed parts give all three
kernel maps. Keep the ambient values definitionally unchanged for
the later action of relative vertex cochains on actual operations.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}

namespace Closed
variable (P : Closed K) (R : Selection p q X)

/-- The relative vertex differential. -/
def rd0 : P.rel0 R →+ P.rel1 R where
  toFun b := ⟨R.d0 b.val, by
    change P.cut1 R (R.d0 b.val) = 0
    rw [← P.d0_cut, show P.cut0 R b.val = 0 from b.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero R.d0)
  map_add' b c := Subtype.ext (map_add R.d0 b.val c.val)

/-- The relative edge differential. -/
def rd1 : P.rel1 R →+ P.rel2 R where
  toFun a := ⟨R.d1 K a.val, by
    change P.cut2 R (R.d1 K a.val) = 0
    rw [← P.d1_cut, show P.cut1 R a.val = 0 from a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (R.d1 K))
  map_add' a b := Subtype.ext (map_add (R.d1 K) a.val b.val)

/-- The relative face differential. -/
def rd2 : P.rel2 R →+ P.rel3 R where
  toFun c := ⟨R.d2 K c.val, by
    change P.cut3 R (R.d2 K c.val) = 0
    rw [← P.d2_cut, show P.cut2 R c.val = 0 from c.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (R.d2 K))
  map_add' a b := Subtype.ext (map_add (R.d2 K) a.val b.val)

variable {R} (H : Frame K R)

include H in
/-- The first two relative differentials compose to zero. -/
theorem rd1_rd0 (b : P.rel0 R) : P.rd1 R (P.rd0 R b) = 0 :=
  Subtype.ext (H.d1_d0 b.val)

include H in
/-- The last two relative differentials compose to zero. -/
theorem rd2_rd1 (h : P.rel1 R) : P.rd2 R (P.rd1 R h) = 0 :=
  Subtype.ext (H.d2_d1 h.val)

/-- The defect is a cocycle in the kernel of restriction. -/
theorem defect_closed (e : P.Fixed H) (a : H.Coherent) :
    P.rd2 R (P.defect H e) = 0 := Subtype.ext (H.closed a)

end Closed
end SHIGURE.Ariadne
