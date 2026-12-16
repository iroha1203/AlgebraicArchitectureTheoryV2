import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData

/-! # Reflection of the two equations in `Tests.valid` for Theorem 10.6

## Implementation notes

The chart identifications need only commute with the individual edges.
On triples the two consecutive squares paste along the same middle
identification. Cancelling the endpoint isomorphisms then lets us use
faithfulness without choosing lifts of any arrows.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T]
  {p q : C ⥤ D}

variable (R : C ⥤ D) [R.Faithful] {A B Z : C} {A' B' Z' : D}

/-- The diagonal equation in `Tests.valid` can be checked after identifying
the vertex of the restricted diagonal with the local vertex. -/
theorem Tests.unit_iff (e : A' ≅ R.obj A) (m : A ⟶ A) (m' : A' ⟶ A')
    (h : e.hom ≫ R.map m = m' ≫ e.hom) : m = 𝟙 _ ↔ m' = 𝟙 _ := by
  conv_rhs => rw [← cancel_mono e.hom]
  rw [← R.map_injective_iff, R.map_id, ← cancel_epi e.hom, h, Category.comp_id,
    Category.id_comp]

/-- The cocycle equation in `Tests.valid` can be checked locally when the
two paths use the same identifications at their initial and final vertices. -/
theorem Tests.triple_iff (e : A' ≅ R.obj A) (f : B' ≅ R.obj B) (g : Z' ≅ R.obj Z)
    (m : A ⟶ B) (n : B ⟶ Z) (k : A ⟶ Z) (m' : A' ⟶ B') (n' : B' ⟶ Z') (k' : A' ⟶ Z')
    (hm : e.hom ≫ R.map m = m' ≫ f.hom) (hn : f.hom ≫ R.map n = n' ≫ g.hom)
    (hk : e.hom ≫ R.map k = k' ≫ g.hom) : m ≫ n = k ↔ m' ≫ n' = k' := by
  rw [← R.map_injective_iff, R.map_comp, ← cancel_epi e.hom, ← Category.assoc, hm,
    Category.assoc, hn, ← Category.assoc, hk, cancel_mono]

end SHIGURE.Transition
