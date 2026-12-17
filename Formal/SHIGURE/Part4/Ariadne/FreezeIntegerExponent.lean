import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerData
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnFinite

/-! # The common exponent on cochains and classes in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)

variable {d : ℕ} (a : ∀ x (z : R.A x), d • z = 0)

include a in
/-- The common exponent on the vertex kernels kills each edge cochain. -/
theorem edge_exponent (T : Set L.Candidate) (x : L.C1 R T) : d • x = 0 := by
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul]
  exact funext fun e => a e.2.1 (x.val e)

include a in
/-- The same exponent kills all relative face cochains. -/
theorem face_exponent (x : L.C2 R) : d • x = 0 := by
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul]
  exact funext fun f => a (K.tgt f) (x.val f)

include a in
/-- The same exponent kills all H¹ classes, so the character extension
theorem applies to restrictions of the dual on cohomology. -/
theorem class_exponent (T : Set L.Candidate) (x : L.H1 T H) : d • x = 0 := by
  obtain ⟨z,rfl⟩ := (whole L H T).onto x
  rw [← map_nsmul]
  have hz : d • z = 0 := Subtype.ext (edge_exponent L a T z.val)
  rw [hz,map_zero]

include a in
/-- The dual cycles and dual coboundaries in the integral realization. -/
theorem integral_images (T : Set L.Candidate) :
    annihilator (fractions d) (AddSubgroup.toIntSubmodule (changes L R T)) =
      (pull (fractions d) (L.d0 R T).toIntLinearMap).ker ∧
    annihilator (fractions d) (AddSubgroup.toIntSubmodule (closed L R T)) =
      (pull (fractions d) (L.d1 R T).toIntLinearMap).range :=
  ⟨ann_image _ (L.d0 R T).toIntLinearMap,
    (integer_images (face_exponent L a) (L.d1 R T).toIntLinearMap).2⟩

end SHIGURE.Ariadne.Freeze
