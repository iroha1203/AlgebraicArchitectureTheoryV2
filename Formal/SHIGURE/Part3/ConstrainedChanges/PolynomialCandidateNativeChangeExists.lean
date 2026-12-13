import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeColumnsExt

/-! # Reading a chosen representative of a native comparison

## Implementation notes

Work with the whole arrow and its theory equation. The existing
change classifier then supplies its actual sheaf maps.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open RealizationFamilies PolynomialCandidateNativePins

variable {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj) (A : SheafPolynomialModel X S.obj m d)
    (B : SheafPolynomialModel X T.obj n e)
/-- Representative lemma for Theorem 8.6. Identifying the base arrow with the chosen interpretation
class lets the bounded models use its primitive sheaf preservation equations. -/
theorem nativeChange_exists (f :
    (⟨S, LocallyFreePolynomialModels.ofBounded A⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)) ⟶
    (⟨T, LocallyFreePolynomialModels.ofBounded B⟩ : TotalCategory (sheafPolynomialDiagramSemantics X)))
    (base : f.base = ObjectProperty.homMk (Theory.ofInterpretation i)) :
    ∃ H : SheafPolynomialChange i A B,
      f = boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H := by
  rcases f with ⟨a, h⟩
  change a = ObjectProperty.homMk (Theory.ofInterpretation i) at base
  subst a
  refine ⟨(LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).symm h, ?_⟩
  unfold boundedSheafPolynomialPrimitiveEdge
  rw [Equiv.apply_symm_apply]

/-- Column formula for Theorem 8.6. A representative from Construction 7.5 supplies the translated
sort and the sheaf map to postcompose with a test column. -/
theorem nativeChange_column (H : SheafPolynomialChange i A B)
    (M : X.Modules) (s : S.obj.signature.SortType) (p : M ⟶ A.str.carrier s) :
    PolynomialCandidateNativePins.map M
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H) ⟨s, p⟩ =
      ⟨i.onSort s, p ≫ H.onSort s⟩ :=
  map_representative M (T := S) (U := T)
    (LocallyFreePolynomialModels.ofBounded A) (LocallyFreePolynomialModels.ofBounded B)
    i (LocallyFreePolynomialModels.boundedChangeHomEquiv i A B H) s p

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
