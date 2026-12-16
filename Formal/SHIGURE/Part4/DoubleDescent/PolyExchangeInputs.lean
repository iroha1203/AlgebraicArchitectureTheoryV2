import Formal.SHIGURE.Part4.DoubleDescent.WholeContextPolynomial

/-! # Changing base and renaming polynomial inputs in Definition 10.4

## Implementation notes

Compare both composites on the injections of the coproduct of input
occurrences. The argument also treats repeated variables and the
empty profile. No ordering of the set of sorts is needed.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
universe u v w t
variable {S T : Scheme.{u}} (f : T ⟶ S)

/-- Pullback of modules respects the comparison that reindexes a coproduct. -/
private theorem reindex_pull {I J : Type u} (e : I ≃ J) (E : J → S.Modules) :
    let F := Scheme.Modules.pullback f
    (Limits.Sigma.reindex e (fun j => F.obj (E j))).hom ≫
      (PreservesCoproduct.iso F E).inv =
    (PreservesCoproduct.iso F (fun i => E (e i))).inv ≫
      F.map (Limits.Sigma.reindex e E).hom := by
  intro F
  apply Limits.Sigma.hom_ext
  intro i
  erw [Limits.Sigma.ι_reindex_hom_assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison,
    PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc, ← F.map_comp,
    Limits.Sigma.ι_reindex_hom]

/-- The two paths from the retyped local input to the original pulled input. -/
theorem atInputs_pull {I J : Type u} (g : I → J) (E : J → S.Modules)
    {Γ : List I} {Δ : List J} (h : Γ.map g = Δ) :
    let F := Scheme.Modules.pullback f
    (atInputs g (fun j => F.obj (E j)) h).hom ≫
      (PreservesCoproduct.iso F (fun p : (Σ j, Var Δ j) => E p.1)).inv =
    (PreservesCoproduct.iso F (fun p : (Σ i, Var Γ i) => E (g p.1))).inv ≫
      F.map (atInputs g E h).hom := by
  subst Δ
  exact reindex_pull f (positions g Γ) (fun p => E p.1)

end SHIGURE.PolyBridge
