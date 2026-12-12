import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraFppf
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedMarkFrame

/-! # Coefficient naturality of the actual independently framed test readout

## Implementation notes

Theorem 8.6 compares local readings after pullback to a common scheme.
Keep the original models, maps and sections together with their frames.
An array alone cannot express the two factorizations of the pullback.
This data type makes sense even before assuming the scheme affine.
Only extraction and comparison of the polynomial readings need affineness.
The fixed marks remain with the original diagram. This projection carries
only the data used for the scalar readout of Definition 8.5.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointOverlap PolynomialCandidatePointPairwise.RawPairwiseGL

/-- The actual primitive models, rectangular maps, local frames and
retained sections on a test scheme, before checking the extra locus. -/
structure FramedTestData {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k) (X : Scheme.{u}) where
  /-- The original polynomial model at each vertex. -/
  model (v : P.shape.Vertex) : SheafPolynomialModel X (P.theory v) (P.rank v) (P.degree v).toSheaf
  /-- The original change on each generating edge. -/
  edge (e : P.shape.Edge) : SheafPolynomialChange (P.interpretation e) (model e.1) (model e.2.1)
  /-- Trivializations for reading the given carriers. -/
  frame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    Marked.freeModuleSheaf X (P.rank v s) ≅ (model v).str.carrier s
  /-- The retained sections before extraction of their columns. -/
  parameter (p : P.Parameter) : Marked.freeModuleSheaf X 1 ⟶
    (model (P.parameterVertex p)).str.carrier (P.parameterSort p)

namespace FramedTestData

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X Y : Scheme.{u}} (D : FramedTestData P X)

/-- The data used for Definition 8.5 are determined by the original models,
their changes, the chosen frames and all retained sections. -/
@[ext] theorem ext {D E : FramedTestData P X} (models : D.model = E.model)
    (edges : HEq D.edge E.edge) (frames : HEq D.frame E.frame)
    (parameters : HEq D.parameter E.parameter) : D = E := by
  cases D
  cases E
  cases models
  cases eq_of_heq edges
  cases eq_of_heq frames
  cases eq_of_heq parameters
  rfl

/-- Restrict the actual test objects and frames along the given scheme map. -/
noncomputable def pullback (g : Y ⟶ X) : FramedTestData P Y where
  model v := (D.model v).pullback g
  edge e := (D.edge e).pullback g
  frame v s := pullFreeFrame g (D.frame v s)
  parameter p := (freeModuleSheafPullbackIso g 1).inv ≫ (Scheme.Modules.pullback g).map (D.parameter p)

variable [IsAffine X]

/-- Use the bounded natural operation in the chosen frame of Definition 8.5. -/
private noncomputable abbrev naturalModel (v : P.shape.Vertex) :
    NaturalModel Γ(X, ⊤) (P.theory v) (P.rank v) :=
  SheafPolynomialModel.toChartNaturalModel (X := X) (T := P.theory v) (rank := P.rank v)
    (P.degree v) (D.model v) (D.frame v)

/-- The fixed interpretation gives the actual rectangular change of Definition 8.5. -/
private noncomputable abbrev naturalEdge (e : P.shape.Edge) :=
  freeChartChangeEquiv (X := X) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1) (D.model e.1) (D.model e.2.1)
    (D.frame e.1) (D.frame e.2.1) (P.interpretation e) (D.edge e)

/-- Read the section in a rank-one source frame as in Definition 8.5. -/
private noncomputable abbrev parameterMatrix (p : P.Parameter) :=
  freeChartLinearMapMatrixEquiv (m := 1) (Iso.refl (Marked.freeModuleSheaf X 1))
    (D.frame (P.parameterVertex p) (P.parameterSort p)) (D.parameter p)

/-- Read the original coefficients, generator matrices and parameters of
the actual models in this single test's frames. -/
noncomputable def readout : P.RawData Γ(X, ⊤) where
  coefficients v := (boundedPrimitivePolynomialEquiv (P.degree v)).symm
    ⟨(naturalModel D v).val, SheafPolynomialModel.toChartNaturalModel_bounded
      (X := X) (T := P.theory v) (rank := P.rank v) (P.degree v) (D.model v) (D.frame v)⟩
  matrices e := (naturalEdge D e).val.matrices
  parameters p i := parameterMatrix D p i 0

variable [IsAffine Y] (g : Y ⟶ X)

omit [IsAffine X] [IsAffine Y] in
/-- The canonical pullback of a retained column acts entrywise in Theorem 8.6. -/
private theorem parameterMatrix_pullback (p : P.Parameter) :
    parameterMatrix (D.pullback g) p = (parameterMatrix D p).map g.appTop.hom := by
  let f := D.frame (P.parameterVertex p) (P.parameterSort p)
  let H := D.parameter p
  let n := P.rank (P.parameterVertex p) (P.parameterSort p)
  change freeChartLinearMapMatrixEquiv (Iso.refl _) (pullFreeFrame g f)
      ((freeModuleSheafPullbackIso g 1).inv ≫ (Scheme.Modules.pullback g).map H) =
    (freeChartLinearMapMatrixEquiv (Iso.refl _) f H).map g.appTop.hom
  rw [freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply]
  have normal :
      (Iso.refl (Marked.freeModuleSheaf Y 1)).hom ≫
        ((freeModuleSheafPullbackIso g 1).inv ≫ (Scheme.Modules.pullback g).map H) ≫ (pullFreeFrame g f).inv =
      canonicalFreePull g 1 n ((Iso.refl (Marked.freeModuleSheaf X 1)).hom ≫ H ≫ f.inv) := by
    simp only [pullFreeFrame, canonicalFreePull, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, Functor.map_comp, Category.id_comp, Category.assoc, n]
  rw [normal, canonicalFreePull_matrix]

/-- The original readout of the actual pulled affine test is the
coefficient restriction of the original readout. This retains the mixed
arrows and the parameter columns without specializing to invertible H. -/
theorem readout_pullback [Algebra k Γ(X, ⊤)] [Algebra k Γ(Y, ⊤)]
    (f : Γ(X, ⊤) →ₐ[k] Γ(Y, ⊤)) (hf : f.toRingHom = g.appTop.hom) :
    (D.pullback g).readout = D.readout.mapCoefficients f := by
  have sectionMap : (g.appLE ⊤ ⊤ (by simp)).hom = g.appTop.hom :=
    congrArg CommRingCat.Hom.hom (g.appLE_eq_app (U := ⊤))
  apply PolynomialDiagramSpec.RawData.ext
  · funext v
    apply (boundedPrimitivePolynomialEquiv (P.degree v)).injective
    apply Subtype.ext
    have mapped := congrArg Subtype.val
      (SheafPolynomialModel.toChartNaturalModel_pullback (X := X) (Y := Y)
        (T := P.theory v) (rank := P.rank v) (P.degree v) (D.model v) (D.frame v) g)
    rw [sectionMap] at mapped
    change (boundedPrimitivePolynomialEquiv (P.degree v) ((D.pullback g).readout.coefficients v)).val =
      (boundedPrimitivePolynomialEquiv (P.degree v) (fun i => f.toRingHom (D.readout.coefficients v i))).val
    have forward := boundedPrimitivePolynomialEquiv_baseChange (P.degree v) f.toRingHom
      (D.readout.coefficients v)
    rw [forward]
    have source := (boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply
      ⟨(naturalModel D v).val, SheafPolynomialModel.toChartNaturalModel_bounded
        (X := X) (T := P.theory v) (rank := P.rank v) (P.degree v) (D.model v) (D.frame v)⟩
    have target := (boundedPrimitivePolynomialEquiv (P.degree v)).apply_symm_apply
      ⟨(naturalModel (D.pullback g) v).val, SheafPolynomialModel.toChartNaturalModel_bounded
        (X := Y) (T := P.theory v) (rank := P.rank v) (P.degree v)
        ((D.pullback g).model v) ((D.pullback g).frame v)⟩
    exact (congrArg Subtype.val target).trans (mapped.trans
      ((congrArg (fun N => N.baseChange g.appTop.hom) (congrArg Subtype.val source)).symm.trans
        (congrArg (fun h => ((boundedPrimitivePolynomialEquiv (P.degree v) (D.readout.coefficients v)).val).baseChange h) hf.symm)))
  · funext e
    have changeRead := freeChartChangeEquiv_pullback_val (X := X) (Y := Y) (S := P.theory e.1) (T := P.theory e.2.1)
      (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
      (D.model e.1) (D.model e.2.1) (D.frame e.1) (D.frame e.2.1) (P.interpretation e) (D.edge e) g
    rw [sectionMap] at changeRead
    change (naturalEdge (D.pullback g) e).val.matrices = ((naturalEdge D e).val.matrices).map f.toRingHom
    exact (congrArg NaturalLinearStateFamily.matrices changeRead).trans
      ((NaturalLinearStateFamily.matrices_semanticBaseChange (naturalEdge D e).val g.appTop.hom).trans
        (congrArg (fun h => (naturalEdge D e).val.matrices.map h) hf.symm))
  · funext p i
    exact (congrArg (fun M => M i 0) (parameterMatrix_pullback D g p)).trans
      (congrArg (fun h : Γ(X, ⊤) →+* Γ(Y, ⊤) => h (parameterMatrix D p i 0)) hf.symm)

end FramedTestData
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
