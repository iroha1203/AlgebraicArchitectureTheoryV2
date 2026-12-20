import Formal.SHIGURE.Part6.RepairObservation.Conservation.Cohomology
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Frozen
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldMap
import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerData

/-! # The second filtration quotient in the scoped complex

## Implementation notes

Both comparisons use the two projections and commutative square of
Theorem 11.23. In particular their targets contain the original scope
inclusion, so the dual comparison can use the same quotient directly.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
variable (H : Frame K R)

/-- The middle successive quotient of the integer-linear filtration. -/
abbrev GroupMiddle (R : Selection p q X) :=
  middle (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range
    (L.d0 R Set.univ).toIntLinearMap.range (L.d1 R Set.univ).toIntLinearMap.ker

/-- Comparison with the original group of classes modulo the smaller classes. -/
def groupClass :
    GroupMiddle L S R ≃ₗ[ℤ]
      (L.H1 Set.univ H ⧸ (L.incH1 H (Set.subset_univ S)).toIntLinearMap.range) :=
  classEquiv (whole L H Set.univ) (smaller L (Set.subset_univ S) H)
    (L.incH1 H (Set.subset_univ S)).toIntLinearMap (integral_square L (Set.subset_univ S) H)

/-- A cycle gives the same additive class under the comparison. -/
theorem groupClass_apply (z : L.Z1 R Set.univ) :
    groupClass L S H (toMiddle (L.inc1 R (Set.subset_univ S)).toIntLinearMap.range
      (L.d0 R Set.univ).toIntLinearMap.range (L.d1 R Set.univ).toIntLinearMap.ker z) =
      (L.incH1 H (Set.subset_univ S)).toIntLinearMap.range.mkQ (L.class1 Set.univ H z) :=
  classEquiv_apply (whole L H Set.univ) (smaller L (Set.subset_univ S) H)
    (L.incH1 H (Set.subset_univ S)).toIntLinearMap (integral_square L (Set.subset_univ S) H) z

variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The middle successive quotient of the linear filtration. -/
abbrev FieldMiddle :=
  middle (permission L (R := R) S k)
    (vertexD L k lin Set.univ).range (edgeD L k lin Set.univ).ker

/-- Comparison with the ordinary linear cokernel of the map on H¹. -/
def fieldClass :
    FieldMiddle L S k lin ≃ₗ[k]
      (classes L H k lin Set.univ ⧸ (includeClasses L (Set.subset_univ S) H k lin).range) :=
  classEquiv (fieldWhole L H k lin Set.univ) (fieldSmaller L (Set.subset_univ S) H k lin)
    (includeClasses L (Set.subset_univ S) H k lin) (field_square L (Set.subset_univ S) H k lin)

/-- A cycle represents the same vector under the linear comparison. -/
theorem fieldClass_apply (z : (edgeD L k lin Set.univ).ker) :
    fieldClass L S H k lin (toMiddle (permission L (R := R) S k)
      (vertexD L k lin Set.univ).range (edgeD L k lin Set.univ).ker z) =
      (includeClasses L (Set.subset_univ S) H k lin).range.mkQ
        ((fieldWhole L H k lin Set.univ).q z) :=
  classEquiv_apply (fieldWhole L H k lin Set.univ) (fieldSmaller L (Set.subset_univ S) H k lin)
    (includeClasses L (Set.subset_univ S) H k lin)
    (field_square L (Set.subset_univ S) H k lin) z

end SHIGURE.Ariadne.Conservation
