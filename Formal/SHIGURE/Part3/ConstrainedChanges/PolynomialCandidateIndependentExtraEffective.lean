import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedAffineExtraReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests

/-! # Effective extra conditions on the independent named affine test

## Implementation notes

Definition 8.5 uses scalars of the test ring. To compare actual
pullbacks along both legs of a refinement in Theorem 8.6 we also need
sections of the pulled sheaves. Use the canonical Gamma-Spec isomorphism
on the entire readout. Choosing an unrelated algebra structure on the
same ring would lose the structural morphism of the affine test.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q)

/-- Identify the structural algebra map with its value on sections. -/
private theorem specGlobalHom_sections {X : Scheme.{u}} {B : CommRingCat.{u}} (h : X ⟶ Spec B) :
    SHIGURE.specGlobalHom h = (Scheme.ΓSpecIso B).inv ≫ Scheme.Γ.map h.op := by
  change ((ΓSpec.adjunction.homEquiv X (op B)).symm h).unop = _
  rw [Adjunction.homEquiv_counit, ΓSpec.adjunction_counit_app]
  rfl

/-- The original test over the coefficient scheme, with the very same
morphism used by the chart's coefficient algebra. -/
abbrev extraTestOver (q : Spec (.of R) ⟶ T.left) : Over (Spec (.of k)) := Over.mk (q ≫ T.hom)

/-- Pull back the actual independent operations and sections to the
chosen test, with its original explicit frames. -/
noncomputable def framedExtraTest : FramedTestData P (Spec (.of R)) where
  model z := (A.model z).pullback q
  edge e := (A.edge e).pullback q
  frame := t.frame
  parameter p := (freeModuleSheafPullbackIso q 1).inv ≫
    (Scheme.Modules.pullback q).map (A.parameter p)

/-- Gamma-Spec normalization of this actual test is a coefficient map
over the original k-algebra, including its structural scheme morphism. -/
noncomputable def extraTestΓSpecAlgHom (q : Spec (.of R) ⟶ T.left) :
    letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    Γ(Spec (.of R), ⊤) →ₐ[k] R := by
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  refine ⟨e.toRingHom, fun x => ?_⟩
  change e ((SHIGURE.specGlobalHom (q ≫ T.hom)).hom x) = extraTestScalarMap (T := T) q x
  rw [specGlobalHom_sections]
  rfl

/-- Normalize an actual framed test from global sections to scalars of
the same affine scheme, retaining every original array entry. -/
theorem framedSpec_readout (D : FramedTestData P (Spec (.of R))) :
    letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    D.readout.mapCoefficients (extraTestΓSpecAlgHom (T := T) q) =
      PolynomialCandidateFullObject.rawData P D.model D.edge D.frame D.parameter := by
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    let N := SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := P.theory v)
      (rank := P.rank v) (P.degree v) (D.model v) (D.frame v)
    let p := (D.readout).coefficients v
    change (fun c => e (p c)) = _
    apply (boundedPrimitivePolynomialEquiv (P.degree v)).injective
    apply Subtype.ext
    have chart := (boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply
      ⟨N.val, SheafPolynomialModel.toChartNaturalModel_bounded
        (X := Spec (.of R)) (T := P.theory v) (rank := P.rank v) (P.degree v) (D.model v) (D.frame v)⟩
    have read := (boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply
      ⟨(PolynomialCandidateFullObject.model P D.model D.frame v).val,
        SheafPolynomialModel.toSpecNaturalModel_bounded
          (R := R) (T := P.theory v) (rank := P.rank v) (P.degree v) (D.model v) (D.frame v)⟩
    calc
      _ = ((boundedPrimitivePolynomialEquiv (P.degree v) p).val).baseChange e.toRingHom :=
        boundedPrimitivePolynomialEquiv_baseChange (P.degree v) e.toRingHom p
      _ = N.val.baseChange e.toRingHom := congrArg (fun M => M.baseChange e.toRingHom) (congrArg Subtype.val chart)
      _ = _ := (SheafPolynomialModel.toSpecNaturalModel_val
        (R := R) (T := P.theory v) (rank := P.rank v) (P.degree v) (D.model v) (D.frame v)).symm.trans
        (congrArg Subtype.val read).symm
  · funext edge
    change (freeChartChangeEquiv (X := Spec (.of R)) (S := P.theory edge.1) (T := P.theory edge.2.1)
      (m := P.rank edge.1) (n := P.rank edge.2.1) (P.degree edge.1) (P.degree edge.2.1) (D.model edge.1) (D.model edge.2.1)
        (D.frame edge.1) (D.frame edge.2.1) (P.interpretation edge) (D.edge edge)).val.matrices.map e.toRingHom =
      (specFreeChartChangeEquiv (R := R) (S := P.theory edge.1) (T := P.theory edge.2.1)
        (m := P.rank edge.1) (n := P.rank edge.2.1) (P.degree edge.1) (P.degree edge.2.1) (D.model edge.1) (D.model edge.2.1)
        (D.frame edge.1) (D.frame edge.2.1) (P.interpretation edge) (D.edge edge)).val.matrices
    rw [specFreeChartChangeEquiv_val, NaturalLinearStateFamily.matrices_semanticBaseChange]
  · rfl

/-- The affine sections readout and original scalar chart readout have
exactly the same coordinates through the actual Gamma-Spec algebra map. -/
theorem framedExtraTest_readout :
    letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    (A.framedExtraTest t).readout.mapCoefficients (extraTestΓSpecAlgHom (T := T) q) =
      OriginalAffineTest.readout A t :=
  framedSpec_readout (q := q) (A.framedExtraTest t)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
