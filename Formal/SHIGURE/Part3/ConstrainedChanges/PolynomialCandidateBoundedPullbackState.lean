import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackInputs

/-! # Actual pulled generator states on fixed module objects -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Once the two carriers are fixed, transport by identities preserves
the original middle module map. -/
private theorem sameModuleMapComposite {Y : Scheme.{u}} {E F : Y.Modules}
    (a : E ⟶ E) (M N : E ⟶ F) (b : F ⟶ F)
    (ha : a = 𝟙 E) (hm : M = N) (hb : b = 𝟙 F) :
    N = a ≫ M ≫ b := by
  subst a
  subst M
  subst b
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The state comparison of the two actual pulled generators, proved on
fixed module objects before assembling the dependent total-category square. -/
theorem boundedGeneratorPullbackScalar {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature}
    {e : SheafPolynomialDegreeBounds T.obj.signature}
    (i : Interpretation S.obj T.obj)
    (A : SheafPolynomialModel X S.obj m d) (B : SheafPolynomialModel X T.obj n e)
    (H : SheafPolynomialChange i A B)
    (s : S.obj.signature.SortType) :
    HEq (((nativePolynomialPullback f).map
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H)).fiber.onSort s)
      ((boundedPullbackFiberIso (S := S) f A).hom.onSort s ≫
        (boundedPulledGenerator (S := S) (T := T) f i A B H).fiber.onSort s ≫
        (((sheafPolynomialDiagramSemantics Y).map
          (boundedPulledGenerator (S := S) (T := T) f i A B H).base.op.toLoc).toFunctor.map
            (boundedPullbackFiberIso (S := T) f B).inv).onSort s) := by
  let K := boundedPulledGenerator (S := S) (T := T) f i A B H
  let t := i.onSort s
  let E := (A.pullback f).str.carrier s
  let F := (B.pullback f).str.carrier t
  let a : E ⟶ E := (boundedPullbackFiberIso (S := S) f A).hom.onSort s
  let b : F ⟶ F := (((sheafPolynomialDiagramSemantics Y).map K.base.op.toLoc).toFunctor.map
    (boundedPullbackFiberIso (S := T) f B).inv).onSort s
  let M : E ⟶ F := K.fiber.onSort s
  let N : E ⟶ F := (Scheme.Modules.pullback f).map (H.onSort s)
  have ha : a = 𝟙 E := boundedPullbackFiberIso_hom (S := S) f A s
  have hb₀ : b = (boundedPullbackFiberIso (S := T) f B).inv.onSort t :=
    LocallyFreePolynomialModels.interpretationPullbackFunctor_map_onSort i
      (boundedPullbackFiberIso (S := T) f B).inv s
  have hb : b = 𝟙 F := hb₀.trans (boundedPullbackFiberIso_inv (S := T) f B t)
  have readK : M = (H.pullback f).onSort s :=
    congrFun (LocallyFreePolynomialModels.boundedChangeHomEquiv_onSort i
      (A.pullback f) (B.pullback f) (H.pullback f)) s
  have hm : M = N := readK.trans (SheafPolynomialChange.pullback_onSort f H s)
  have pulled := nativePolynomialPullback_state_onSort f (S := S) (T := T) i A B H s
  exact heq_of_eq (pulled.trans (sameModuleMapComposite a M N b ha hm hb))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
