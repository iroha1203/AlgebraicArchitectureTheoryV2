import Formal.SHIGURE.Part4.Ariadne.FreezeFieldMap
import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictLoss
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnField

/-! # The dual short exact sequence for linear transport in Theorem 11.23

## Implementation notes

The range of the inclusion of edge cochains realizes the smaller scope inside the
larger one. Using this range for both annihilators keeps the support condition on
representatives and on dual coboundaries. Choosing a complement to the smaller
cohomology space would lose this description of the first arrow.
-/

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

/-- The left term of Theorem 11.23 for the linear differentials of (11.4). -/
abbrev fieldLoss :=
  lost k (vertexD L k lin T).range (edgeD L k lin T).ker (includeEdges L (R := R) i k).range

/-- Evaluate a supported dual cycle on the cohomology of the larger scope. -/
def fieldInto : fieldLoss L i k lin →ₗ[k] (classes L H k lin T →ₗ[k] k) :=
  (fieldWhole L H k lin T).into k (includeEdges L (R := R) i k).range

/-- Theorem 11.23 for nested scopes and linear transport. Extension of
functionals works over any field without a dimension hypothesis. -/
theorem field_sequence :
    Function.Injective (fieldInto L i H k lin) ∧
    Function.Exact (fieldInto L i H k lin) (includeClasses L i H k lin).dualMap ∧
    Function.Surjective (includeClasses L i H k lin).dualMap :=
  (fieldWhole L H k lin T).sequence k (fieldSmaller L i H k lin) (includeClasses L i H k lin)
    (field_square L i H k lin) linear_onto linear_onto (includeClasses_injective L i H k lin)

/-- Identify the supported quotient with the dual of the cohomology
classes lost on shrinking the scope from T to S in Theorem 11.23. -/
def fieldLostDual :
    fieldLoss L i k lin ≃ₗ[k] ((classes L H k lin T ⧸ (includeClasses L i H k lin).range) →ₗ[k] k) :=
  (fieldWhole L H k lin T).lostDual k (fieldSmaller L i H k lin) (includeClasses L i H k lin)
    (field_square L i H k lin) linear_onto linear_onto (includeClasses_injective L i H k lin)

end SHIGURE.Ariadne.Freeze
