import Formal.SHIGURE.Part4.Ariadne.FiberInputData

/-! # Functor on all corrections and reidentifications in Theorems 11.21 and 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

variable (F : C ⟶ D) (δ : C.X 2)

/-- Read the cochain square directly on underlying elements. -/
theorem square (i j : ℕ) (x : C.X i) : D.d i j (F.f i x) = F.f j (C.d i j x) :=
  ConcreteCategory.congr_hom (F.comm i j) x

/-- A closed element gives a closed element of the target. -/
theorem closed (h : C.d 2 3 δ = 0) : D.d 2 3 (F.f 2 δ) = 0 := by
  rw [square, h, map_zero]

/-- Push forward a correction by the degree-one map. -/
def image (a : Object C δ) : Object D (F.f 2 δ) where
  value := F.f 1 a.value
  law := by rw [square, a.law, map_neg]

/-- All arrows are sent by the degree-zero map. -/
def compare : Object C δ ⥤ Object D (F.f 2 δ) where
  obj := image F δ
  map {a b} f := {
    label := F.f 0 f.label
    target := by
      change F.f 1 b.value = F.f 1 a.value + D.d 0 1 (F.f 0 f.label)
      rw [f.target, map_add, square] }
  map_id _ := Move.ext (map_zero _)
  map_comp f g := Move.ext (map_add _ f.label g.label)

/-- Corrections are mapped in degree one. -/
theorem compare_value (a : Object C δ) :
    ((compare F δ).obj a).value = F.f 1 a.value := rfl

/-- The entire label is mapped, including all stabilizers. -/
theorem compare_label {a b : Object C δ} (g : a ⟶ b) :
    ((compare F δ).map g).label = F.f 0 g.label := rfl

/-- Identity comparisons act identically. -/
theorem compare_id : compare (𝟙 C) δ = 𝟭 (Object C δ) := rfl

/-- Successive comparisons agree strictly with the composite. -/
theorem compare_comp (G : D ⟶ E) :
    compare (F ≫ G) δ = compare F δ ⋙ compare G (F.f 2 δ) := rfl

end SHIGURE.Ariadne.Recovery
