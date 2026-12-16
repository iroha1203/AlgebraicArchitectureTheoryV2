import Formal.SHIGURE.Part4.Ariadne.StrictifyData
import Formal.SHIGURE.Part4.Ariadne.BinaryTest

/-! # Triple overlap tests for the loop presentation of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- Three copies of the full presentation form a finite closed cover. -/
theorem three_cover : Closed.FiniteCover (fun _ : Fin 3 => Closed.whole cells) :=
  ⟨inferInstance, fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩,
    fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩

/-- Every ordered comparison may independently translate the vertex. -/
def threeLinks (b : Fin 3 → Fin 3 → G) :
    Strictify.Family (frame (1 : G)) freeLayout.P (fun _ : Fin 3 => Closed.whole cells) where
  obj _ := onWhole G
  link i j := (wholeOverlap G (b i j)).iso

/-- Read the three-fold condition on actual group elements. -/
theorem three_iff (b : Fin 3 → Fin 3 → G) :
    (threeLinks G b).Cocycle ↔ ∀ i j k, b i j * b j k = b i k := by
  constructor
  · intro h i j k
    have e := congrArg ((selection G).act (x := vertex))
      (h i j k vertex trivial trivial trivial)
    rw [Selection.act_add] at e
    exact e
  · intro h i j k x hi hj hk
    apply (selection G).act_injective
    rw [Selection.act_add]
    exact h i j k

/-- Differences of individual shifts give a compatible family. -/
theorem three_good (v : Fin 3 → G) :
    (threeLinks G (fun i j => v i * (v j)⁻¹)).Cocycle := by
  rw [three_iff]
  intro i j k
  rw [← mul_assoc, inv_mul_cancel_right]

/-- The comparison on the first two successive overlaps can be trivial
while the direct comparison is a nonidentity. -/
theorem three_bad (g : G) (hg : g ≠ 1) :
    ¬(threeLinks G (fun i j => if i = 0 ∧ j = 2 then g else 1)).Cocycle := by
  intro h
  have e := (three_iff G _).mp h 0 1 2
  exact hg (by simpa using e.symm)

end SHIGURE.Ariadne.ReferenceExample
