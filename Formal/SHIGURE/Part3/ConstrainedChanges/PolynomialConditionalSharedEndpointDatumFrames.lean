import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDatum

/-!
# Source frames on the original shared endpoint refinement

## Implementation notes

Use the actual frames already chosen for the original cover refinement. This places the
original endpoint family and the overlap matrices in the same coordinates. Rechoosing frames
for the descended source would require a new change-of-basis comparison.
-/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)


local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F

/-- The refined datum has the actual left frame supplied by the common refinement. -/
noncomputable def refinedDatumSourceFrame (i : (Cᵣ).I₀) (s : sig.SortType) :
    Marked.freeModuleSheaf ((Cᵣ).X i) (rank s) ≅ ((Dᵣ).obj i).str.carrier s :=
  (sharedEndpointSourceFrame E rank d cover D F i s) ≪≫
    eqToIso (congrArg (fun B => B.str.carrier s) (sharedEndpointRefinedData_obj E rank d cover D F i).symm)

end SHIGURE.PolynomialRealizations
