import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverNativeCounit

/-! # The C2 model counit on arbitrary named module columns

## Implementation notes

The fixed-theory inclusion in the total category adds a theory
unit to the state map. The same unit acts on columns as the
identity arrow at the target.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
open PolynomialCandidateNativePins

variable {X : Scheme.{u}} {S : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds S.obj.signature}
    {A B : SheafPolynomialModel X S.obj m d}

/-- For Theorem 8.6 the counit of Proposition 7.9 acts on each
column by the given model comparison, preserving its sort and domain. -/
theorem boundedNativeCounit_map (c : A ≅ B)
    {M : X.Modules} (s : S.obj.signature.SortType) (p : M ⟶ A.str.carrier s) :
    map M (boundedNativeCounit (U := S) c).hom ⟨s, p⟩ = ⟨s, p ≫ c.hom.onSort s⟩ := by
  let Y : TotalCategory (sheafPolynomialDiagramSemantics X) := ⟨S, LocallyFreePolynomialModels.ofBounded B⟩
  have h := congrFun (PolynomialCandidateNativePins.map_id M Y) ⟨s, p ≫ c.hom.onSort s⟩
  refine Eq.trans ?_ h
  change (⟨s, (p ≫ c.hom.onSort s ≫ (𝟙 Y : Y ⟶ Y).fiber.onSort s) ≫
    eqToHom (pullback_carrier (𝟙 Y : Y ⟶ Y).base Y.fiber s)⟩ : Points M Y) = _
  rw [← Category.assoc p]
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
