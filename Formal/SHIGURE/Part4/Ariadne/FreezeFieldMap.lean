import Formal.SHIGURE.Part4.Ariadne.FreezeFieldClass

/-! # The linear map of actual cohomology groups -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The original map on cohomology with its scalar law. -/
def includeClasses : classes L H k lin S →ₗ[k] classes L H k lin T :=
  { L.incH1 H i with
    map_smul' := by
      intro a z
      obtain ⟨w,rfl⟩ := (fieldWhole L H k lin S).onto z
      rw [← map_smul]
      rfl }

/-- Evaluation agrees with the permission enlargement in Theorem 11.5. -/
theorem includeClasses_apply (z : classes L H k lin S) :
    readClasses L H k lin T (includeClasses L i H k lin z) =
      L.incH1 H i (readClasses L H k lin S z) := rfl

/-- The permission map is injective as a linear map. -/
theorem includeClasses_injective : Function.Injective (includeClasses L i H k lin) :=
  incH1_injective L H i

/-- The two projections read the same cycle before and after inclusion. -/
theorem field_square (z : ↥((edgeD L k lin T).ker ⊓ (includeEdges L (R := R) i k).range)) :
    includeClasses L i H k lin ((fieldSmaller L i H k lin).q z) =
      (fieldWhole L H k lin T).q ⟨z.val,z.property.1⟩ := rfl

end SHIGURE.Ariadne.Freeze
