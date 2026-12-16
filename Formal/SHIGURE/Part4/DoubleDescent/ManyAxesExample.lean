import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesData
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeExample

/-! # One failed mixed square among two residual directions

On the common restriction of Example 10.5 one direction compares the
first open label with itself. The other compares both open labels.
Only the latter sees a swap on the second open.
-/

noncomputable section
namespace SHIGURE.Transition.Grid.Example
open CategoryTheory AlgebraicGeometry Copying MixedSquare.Example
variable (S : Scheme.{0})

/-- The first residual test is diagonal, the second crosses to the second open. -/
def faces (i : Bool) : Face (labels S).p (labels S).q (labels S).r
    (if i then (labels S).s else (labels S).r) (ZariskiSheaf S) :=
  ⟨𝟭 _, 𝟭 _, (labels S).r, if i then (labels S).s else (labels S).r,
    ⟨Iso.refl _, Iso.refl _⟩, ⟨Iso.refl _, Iso.refl _⟩⟩

/-- The vertical labels are identified without a swap on either test. -/
def vertical (i : Bool) :
    ((faces S i).grid.r.obj (two S, two S)) ≅ ((faces S i).grid.s.obj (two S, two S)) := by
  cases i <;> exact Iso.refl _

/-- The diagonal test alone misses the obstruction on the cross test. -/
theorem residual_contrast (x : S) :
    let θ := (Iso.refl (two S)).prod (swap S)
    let η := Pi.isoMk (vertical S)
    (Face.combine (faces S)).Mixed (X := (two S, two S)) (Iso.refl _) η ∧
    (faces S false).grid.Mixed (X := (two S, two S)) θ (vertical S false) ∧
    ¬ (Face.combine (faces S)).Mixed (X := (two S, two S)) θ η := by
  intro θ η
  rw [Face.mixed_iff, Face.mixed_iff]
  refine ⟨fun i => ?_, ?_, fun h => (contrast S x).2 (h true)⟩
  · cases i <;> exact (contrast S x).1
  · exact (contrast S x).1

end SHIGURE.Transition.Grid.Example
