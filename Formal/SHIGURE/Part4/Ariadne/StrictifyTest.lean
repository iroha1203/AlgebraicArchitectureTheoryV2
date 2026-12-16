import Formal.SHIGURE.Part4.Ariadne.StrictifyExample
import Formal.SHIGURE.Part4.Ariadne.StrictifyDescent

/-! # Global realizations of three prescribed loop comparisons in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- The actual comparison triangle can be filled precisely for multiplicative triples. -/
theorem three_global_iff (b : Fin 3 → Fin 3 → G) :
    (∃ (D : Repair (frame (1 : G)) freeLayout Set.univ)
        (e : ∀ _ : Fin 3, onWhole G ≅ LocalRepair.ofGlobal D (Closed.whole cells)),
      ∀ (i j : Fin 3) (x : Quiver.SingleObj Bool),
        (e i).hom.app ⟨x, trivial⟩ = (e j).hom.app ⟨x, trivial⟩ *
          ((threeLinks G b).link i j).hom.app ⟨x, trivial, trivial⟩) ↔
      ∀ i j k, b i j * b j k = b i k := by
  rw [← three_iff, Strictify.Family.finite_iff freeLayout _ three_cover]
  constructor
  · rintro ⟨D, e, h⟩
    exact ⟨D, e, fun i j x _ _ => h i j x⟩
  · rintro ⟨D, e, h⟩
    exact ⟨D, e, fun i j x => h i j x trivial trivial⟩

end SHIGURE.Ariadne.ReferenceExample
