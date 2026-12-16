import Formal.SHIGURE.Part4.Ariadne.RepairRecovery
import Formal.SHIGURE.Part4.Ariadne.RepairSquare

/-! # Recovering translations from reidentifications in Theorem 11.5

## Implementation notes

Use the actual vertex component to define the coordinate even at
vertices on forbidden edges. The difference of the two admissible
edge cochains automatically lies in the scoped subgroup. Hence only
its differential, and not each vertex component, must vanish on
forbidden edges.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Reident
variable {A B : Repair H L S} (f : Reident A B)

/-- Read the vertex components as elements of the kernel. -/
def vertex : R.C0 := fun x => (R.coordinates x).symm (Additive.ofMul (f.app x))

/-- At fixed vertices the reidentification must be trivial. -/
theorem relative : f.vertex ∈ L.P.rel0 R := by
  change L.P.cut0 R f.vertex = 0
  funext v
  change (R.coordinates v.val).symm (Additive.ofMul (f.app v.val)) = 0
  rw [f.fixed v.val v.property]
  rfl

/-- The commuting squares read exactly as addition of a differential. -/
theorem difference : B.coord = A.coord + R.d0 f.vertex := by
  apply (R.square_iff _ _ _).mp
  rw [A.adjusted_coord, B.adjusted_coord]
  exact f.square

/-- The support constraint on the vertex differential follows from
the support of the two endpoints of the reidentification. -/
theorem admissible : f.vertex ∈ L.C0 R S :=
  L.mem_C0_of_difference R ⟨f.vertex, f.relative⟩ A.solve.h B.solve.h f.difference

/-- Extract the translation, retaining every vertex coordinate. -/
def translate : Translation A.solve B.solve where
  b := ⟨f.vertex, f.admissible⟩
  target := Subtype.ext f.difference

/-- An allowed translation recovers an actual reidentification. -/
def ofTranslation (a : Translation A.solve B.solve) : Reident A B where
  app x := R.vertical (a.b.val x)
  fixed x hx := by
    have e : a.b.val x = 0 :=
      congrFun (show L.P.cut0 R a.b.val = 0 from a.b.property.1) ⟨x, hx⟩
    rw [e]
    rfl
  square := by
    have t : B.coord = A.coord + R.d0 a.b.val := congrArg Subtype.val a.target
    have h := (R.square_iff _ _ _).mpr t
    rw [A.adjusted_coord, B.adjusted_coord] at h
    exact h

end Reident
end SHIGURE.Ariadne
