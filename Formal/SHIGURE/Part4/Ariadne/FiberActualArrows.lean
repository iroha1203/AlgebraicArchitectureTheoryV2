import Formal.SHIGURE.Part4.Ariadne.FiberActualData

/-! # All triangles and their vertex labels in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open ConstrainedChanges
variable (F : C ⟶ D) (k : Object D (F.f 2 δ))
variable (x y : Fiber F k)

/-- The admissible labels from one chosen pair to another. -/
abbrev Labels := {a : C.X 0 // y.fst.value = x.fst.value + C.d 0 1 a ∧
    y.iso.hom.label = x.iso.hom.label - F.f 0 a}

/-- Commutativity of the triangle subtracts the image of a label. -/
theorem triangle (f : x.fst ⟶ y.fst) :
    (compare F δ).map f ≫ y.iso.hom = x.iso.hom ↔
      y.iso.hom.label = x.iso.hom.label - F.f 0 f.label := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact ⟨fun e => congrArg Move.label e, fun e => Move.ext e⟩

/-- Recover the entire morphism from the source label. The discrete
point on the right contributes no further choice. -/
def labels : (x ⟶ y) ≃ Labels F k x y where
  toFun f := ⟨f.fst.label, f.fst.target, (triangle F k x y f.fst).mp
    (endpointFiber_hom_condition _ _ f)⟩
  invFun a := endpointFiberHom (compare F δ) k ⟨a.val,a.property.1⟩
    ((triangle F k x y _).mpr a.property.2)
  left_inv _ := Limits.CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The identity has label zero. -/
theorem labels_id : (labels F k x x (𝟙 x)).val = 0 := rfl

/-- Composition adds labels, including those that act trivially on the pair. -/
theorem labels_comp {z : Fiber F k} (f : x ⟶ y) (g : y ⟶ z) :
    (labels F k x z (f ≫ g)).val = (labels F k x y f).val + (labels F k y z g).val := rfl

end SHIGURE.Ariadne.Recovery
