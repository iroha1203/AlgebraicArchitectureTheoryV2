import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceComparisonEquivalence

/-! # Actual rule comparison words recover the whole named model comparison -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (c : k →+* R)

private abbrev Rules := SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c)

private abbrev evaluated (x : Rules (I := I) c) :=
  (PolynomialRules.actualEvaluation I.generator.presentation c).obj x

/-- Evaluate an arbitrary comparison word in the original rule quotient
as a comparison of its actual interpreted Part I diagrams, and recover the
entire original quotient arrow from that comparison. -/
def actualComparisonEquiv (x y : Rules (I := I) c) :
    (x ⟶ y) ≃ I.ModelComparison c (evaluated (I := I) c x) (evaluated (I := I) c y) where
  toFun f :=
    ModelComparison.ofSemantic ((PolynomialRules.actualEvaluation I.generator.presentation c).map f)
  invFun m :=
    PolynomialRules.oneLetter I.generator.presentation c x y (ObjectProperty.homMk m.toSemantic)
  left_inv f := by
    change PolynomialRules.oneLetter I.generator.presentation c x y
      (ObjectProperty.homMk (ModelComparison.ofSemantic (I := I)
        ((PolynomialRules.actualEvaluation I.generator.presentation c).map f)).toSemantic) = f
    rw [show (ModelComparison.ofSemantic (I := I)
      ((PolynomialRules.actualEvaluation I.generator.presentation c).map f)).toSemantic =
        (PolynomialRules.actualEvaluation I.generator.presentation c).map f from
      ModelComparison.semanticEquiv.left_inv _]
    exact PolynomialRules.oneLetter_evaluation I.generator.presentation c x y f
  right_inv m := by
    apply ModelComparison.ext_carrier
    let E := PolynomialRules.ruleEvaluation I.generator.presentation c
    let f : E.obj x ⟶ E.obj y := ObjectProperty.homMk m.toSemantic
    have h := (PolynomialRules.ruleFullyFaithful I.generator.presentation c).map_preimage f
    change (PolynomialRules.ruleEvaluation I.generator.presentation c).map
      (PolynomialRules.oneLetter I.generator.presentation c x y (ObjectProperty.homMk m.toSemantic)) =
        ObjectProperty.homMk m.toSemantic at h
    change @(((PolynomialRules.ruleEvaluation I.generator.presentation c).map
      (PolynomialRules.oneLetter I.generator.presentation c x y
        (ObjectProperty.homMk m.toSemantic))).hom).onCarrier = @m.onCarrier
    rw [h]
    rfl

/-- Evaluation of comparison words reads the same linear maps as the literal
rule evaluator. In particular this applies before any matrix normalization. -/
theorem actualComparisonEquiv_apply {x y : Rules (I := I) c} (f : x ⟶ y) :
    I.actualComparisonEquiv c x y f =
      ModelComparison.ofSemantic
        ((PolynomialRules.actualEvaluation I.generator.presentation c).map f) := rfl

/-- Recover the original matrix word by extracting a single label from the
naturally linear comparison of genuine diagrams. -/
theorem actualComparisonEquiv_symm_apply {x y : Rules (I := I) c}
    (m : I.ModelComparison c (evaluated (I := I) c x) (evaluated (I := I) c y)) :
    (I.actualComparisonEquiv c x y).symm m =
      PolynomialRules.oneLetter I.generator.presentation c x y (ObjectProperty.homMk m.toSemantic) := rfl

/-- Read the resulting comparison's exact matrix label at the recovered
coefficient records of the original rule endpoints. -/
def actualComparisonMatrix {x y : Rules (I := I) c}
    (m : I.ModelComparison c (evaluated (I := I) c x) (evaluated (I := I) c y)) :
    (PolynomialRules.coefficientNormalization I.generator.presentation c).obj x ⟶
      (PolynomialRules.coefficientNormalization I.generator.presentation c).obj y :=
  (PolynomialRules.matrixMeaning c ((PolynomialRules.ruleEvaluation I.generator.presentation c).obj x).obj
    ((PolynomialRules.ruleEvaluation I.generator.presentation c).obj y).obj).symm m.toSemantic

/-- Extracting the matrix from the real diagram comparison reproduces the
label of the original rule word, even for a composite quotient arrow. -/
theorem actualComparisonMatrix_eval {x y : Rules (I := I) c} (f : x ⟶ y) :
    I.actualComparisonMatrix c (I.actualComparisonEquiv c x y f) =
      (PolynomialRules.coefficientNormalization I.generator.presentation c).map f := rfl

/-- The full comparison, including retained global labels, preserves identity. -/
theorem actualComparison_id (x : Rules (I := I) c) :
    I.actualComparisonEquiv c x x (𝟙 x) =
      ModelComparison.id (evaluated (I := I) c x) := by
  rw [actualComparisonEquiv_apply,
    (PolynomialRules.actualEvaluation I.generator.presentation c).map_id x]
  rfl

/-- The full comparison evaluates composition by composing both endpoint maps. -/
theorem actualComparison_comp {x y z : Rules (I := I) c} (f : x ⟶ y) (g : y ⟶ z) :
    I.actualComparisonEquiv c x z (f ≫ g) =
      (I.actualComparisonEquiv c x y f).comp (I.actualComparisonEquiv c y z g) := by
  rw [actualComparisonEquiv_apply, Functor.map_comp, actualComparisonEquiv_apply,
    actualComparisonEquiv_apply]
  apply ModelComparison.ext_carrier
  rfl

/-- The comparison of actual rule candidates commutes with the full
original named model maps along every interpreted word. -/
theorem actualComparison_square {x y : Rules (I := I) c} (f : x ⟶ y)
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    let m := I.actualComparisonEquiv c x y f
    I.actualWordModelHom c x T p ≫ (I.wordInterpretation p).pullback.map (m.vertex b T).hom =
      (m.vertex a T).hom ≫ I.actualWordModelHom c y T p :=
  (I.actualComparisonEquiv c x y f).word T p

/-- The identity comparison word evaluates to the identity of each real model. -/
theorem actualComparison_vertex_id (x : Rules (I := I) c) (v : Fin V.vertexCount)
    (T : Type u) [CommRing T] [Algebra R T] :
    ((I.actualComparisonEquiv c x x (𝟙 x)).vertex v T).hom = 𝟙 (I.modelAt c (evaluated (I := I) c x) v T) := by
  rw [actualComparisonEquiv_apply,
    (PolynomialRules.actualEvaluation I.generator.presentation c).map_id x]
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro s z
  cases s <;> rfl

/-- Composing comparison words composes the genuine Part I model maps. -/
theorem actualComparison_vertex_comp {x y z : Rules (I := I) c} (f : x ⟶ y) (g : y ⟶ z)
    (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    ((I.actualComparisonEquiv c x z (f ≫ g)).vertex v T).hom =
      ((I.actualComparisonEquiv c x y f).vertex v T).hom ≫
        ((I.actualComparisonEquiv c y z g).vertex v T).hom := by
  rw [actualComparisonEquiv_apply, Functor.map_comp, actualComparisonEquiv_apply,
    actualComparisonEquiv_apply]
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro s w
  cases s <;> rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
