import Formal.SHIGURE.Part4.Ariadne.NetworkRowsData
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference
import Mathlib.CategoryTheory.Endomorphism

/-! # Reidentifications and isomorphism classes in Example 11.14

## Implementation notes

The sole vertex is fixed for both choices of the repeated edge.
The vertex label determines the arrow, while its differential
determines the change of row. This gives a direct inverse to the
component projection. Choosing a base repair would exclude the
empty entries of the table.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower CategoryTheory

variable (reflect : Bool) (x y : F) (S : Set design.Candidate)
local notation "R" => ops reflect x y

/-- Example 11.14. Fixing p forces the entire vertex array of
every reidentification in Theorem 11.13 to vanish. -/
theorem hom_subsingleton (A B : Repairs reflect x y S) : Subsingleton (A ⟶ B) := by
  let M := moveEquiv R R cells (fun _ => 0) (aligned reflect x y) design S A B
  constructor
  intro f g
  apply M.injective
  apply Subtype.ext
  exact (degree_zero reflect x y (M f).val (M f).property.1).1.trans
    (degree_zero reflect x y (M g).val (M g).property.1).1.symm

/-- Example 11.14. A move preserves every edge label because
its differential vanishes. The rows recover the actual repairs. -/
theorem nonempty_hom_iff_eq (A B : Repairs reflect x y S) :
    Nonempty (A ⟶ B) ↔ A = B := by
  constructor
  · rintro ⟨f⟩
    let m := moveEquiv R R cells (fun _ => 0) (aligned reflect x y) design S A B f
    have h := m.property.2
    have hd : vertexTest (table ∘ R) m.val = 0 :=
      (degree_zero reflect x y m.val m.property.1).2
    rw [hd, add_zero] at h
    apply (repairRows R R cells (fun _ => 0) (aligned reflect x y) design S).injective
    exact Subtype.ext h.symm
  · rintro rfl
    exact ⟨𝟙 A⟩

/-- Example 11.14. The identity is the unique element of the
categorical automorphism group of each existing repair. -/
def uniqueAut (A : Repairs reflect x y S) : Unique (Aut A) where
  default := 1
  uniq f := Aut.ext ((hom_subsingleton reflect x y S A A).allEq f.hom _)

/-- Example 11.14. Taking isomorphism classes preserves the
entire set of objects in every column, including the empty case. -/
def componentsEquiv :
    Components (diagram reflect x y) design S ≃ Repairs reflect x y S where
  toFun := Quotient.lift id fun A B h =>
    (nonempty_hom_iff_eq reflect x y S A B).mp
      (Groupoid.isIsomorphic_iff_nonempty_hom.mp h)
  invFun := Repair.component
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.Network
