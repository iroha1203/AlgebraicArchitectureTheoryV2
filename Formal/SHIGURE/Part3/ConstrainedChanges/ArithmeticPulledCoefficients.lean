import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSpecLaw
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasLaw
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraEffective

/-! # Reading each original vertex in the specified affine test of Definition 8.5 -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  {T : Over (Spec (.of k))}

/-- The chart algebra is the normalization of the pulled scalar map. -/
theorem test_scalars (q : Spec (.of R) ⟶ T.left) :
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom.comp
      (q.appTop.hom.comp (specGlobalHom T.hom).hom) = extraTestScalarMap (T := T) q := by
  have e : q.appTop.hom.comp (specGlobalHom T.hom).hom = (specGlobalHom (q ≫ T.hom)).hom :=
    congrArg (fun f : CommRingCat.of k ⟶ Γ(Spec (.of R), ⊤) => f.hom)
      (specGlobalHom_precomp q T.hom).symm
  rw [e]
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  ext x
  exact (extraTestΓSpecAlgHom (T := T) q).commutes x

open PolynomialCandidateFullObject

/-- Recover the actual chart model from its bounded array at a vertex
before applying the arithmetic coefficient criterion of Proposition 7.9. -/
private theorem raw_vertex
    (M : ∀ v, SheafPolynomialModel (Spec (.of R)) (P.theory v)
      (P.rank v) (P.degree v).toSheaf)
    (H : ∀ e : P.shape.Edge, SheafPolynomialChange (P.interpretation e) (M e.1) (M e.2.1))
    (frame : ∀ v s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅
      (M v).str.carrier s)
    (parameter : ∀ p : P.Parameter,
      RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶
        (M (P.parameterVertex p)).str.carrier (P.parameterSort p)) (v : P.shape.Vertex) :
    (rawData P M H frame parameter).vertex v = (model P M frame v).val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply
    ⟨(model P M frame v).val, SheafPolynomialModel.toSpecNaturalModel_bounded
      (R := R) (T := P.theory v) (rank := P.rank v) (P.degree v) (M v) (frame v)⟩)

variable (A : IndependentMarkedDiagram P T) {q : Spec (.of R) ⟶ T.left}

/-- In an arbitrary frame of the pulled diagram the residual test detects
the very same sheaf Laws, with the actual structural algebra map. -/
theorem coefficients_iff_pulled (a : A.OriginalAffineTest q) :
    letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
    L.Coefficients (OriginalAffineTest.readout A a) ↔ L.PulledHolds A q := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  let C := OriginalAffineTest.toFramedAffineChart A a
  rw [L.coefficients_iff]
  refine forall_congr' fun v => Iff.trans (L.generators_iff _ v) ?_
  have e := raw_vertex (P := P) (A.affinePulledModel C) (A.affinePulledEdge C)
    C.frame (A.affineParameter C) v
  change (OriginalAffineTest.readout A a).vertex v = _ at e
  rw [e]
  refine forall_congr' fun i => ?_
  have h := SheafPolynomialModel.satisfiesLaw_iff_specChart
    (R := R) (T := P.theory v) (rank := P.rank v) (P.degree v)
    ((A.model v).pullback q) (a.frame v)
    (q.appTop.hom.comp (specGlobalHom T.hom).hom) (L.law v i).2.2
  rw [test_scalars q] at h
  exact h.symm

end SHIGURE.ConstrainedChanges.DiagramLaws
