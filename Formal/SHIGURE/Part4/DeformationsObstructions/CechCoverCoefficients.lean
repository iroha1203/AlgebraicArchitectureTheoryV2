import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverFaces
import Mathlib.Algebra.Category.Grp.Abelian

/-! # Abelian coefficients and restrictions in Section 12.4 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)

/-- Coefficients need only be given on the intersection diagram. -/
abbrev Coeff := (Region U)ᵒᵖ ⥤ Ab.{w}

variable {U} (M : Coeff.{u,v,w} U)

omit [LinearOrder I] in
/-- The group of sections on a region. -/
abbrev sections (A : Region U) := M.obj (op A)

omit [LinearOrder I] in
/-- Restriction along an actual inclusion. -/
def res {A B : Region U} (h : A ≤ B) : sections M B →+ sections M A :=
  (M.map (homOfLE h).op).hom

omit [LinearOrder I] in
/-- Restriction to the same region is the identity. -/
theorem res_self {A : Region U} (x : sections M A) : res M le_rfl x = x := by
  unfold res
  rw [show (homOfLE (le_refl A)).op = 𝟙 _ from Subsingleton.elim _ _, M.map_id]
  rfl

omit [LinearOrder I] in
/-- Successive restrictions are exactly restriction to the smaller region. -/
theorem res_res {A B C : Region U} (h : A ≤ B) (k : B ≤ C) (x : sections M C) :
    res M h (res M k x) = res M (h.trans k) x := by
  unfold res
  rw [show (homOfLE (h.trans k)).op = (homOfLE k).op ≫ (homOfLE h).op from
    Subsingleton.elim _ _, M.map_comp]
  rfl

/-- The ordered Čech cochains with the section group at each intersection. -/
abbrev Cochains (n : ℕ) := ∀ s : Simplex I n, sections M (overlap U s)

/-- Restrict the component on the face with index i. -/
def component {n : ℕ} (s : Simplex I (n+1)) (i : Fin (n+2)) :
    Cochains M n →+ sections M (overlap U s) where
  toFun x := res M (face_le U s i) (x (face s i))
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

end SHIGURE.Cech
