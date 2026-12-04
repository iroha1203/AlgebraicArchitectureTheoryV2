import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceWords

/-! # Comparisons of the same original named models and their actual word maps -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (c : k →+* R) {A B : SemanticObject I.generator.presentation c}

/-- A natural comparison is an actual isomorphism of the original named
vertex models, including every declared native scalar component. -/
def vertexModelIso (m : SemanticComparison A.val B.val)
    (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    I.modelAt c A v T ≅ I.modelAt c B v T where
  hom := ObjectProperty.homMk (namedComparisonMap (T := T) S.charts.declared S.geometry.native c m)
  inv := ObjectProperty.homMk (namedComparisonMap (T := T) S.charts.declared S.geometry.native c m.symm)
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    cases s with
    | none => rfl
    | some s => exact (m.onCarrier s.down.val).symm_apply_apply x
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    cases s with
    | none => rfl
    | some s => exact (m.onCarrier s.down.val).apply_symm_apply x

/-- The comparison square lives in the original model category, with its
target the genuine full named pullback at the same interpreted word. -/
def WordSquare (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b)
    (fa : I.modelAt c A a T ⟶ I.modelAt c B a T) (fb : I.modelAt c A b T ⟶ I.modelAt c B b T) : Prop :=
  I.wordModelHom c A p ≫ (I.wordInterpretation p).pullback.map fb =
    fa ≫ I.wordModelHom c B p

private theorem generatorCarrier_comm (m : SemanticComparison A.val B.val)
    (T : Type u) [CommRing T] [Algebra R T] (g : Fin V.generatorCount)
    (s : V.PartISort (V.source g)) (x : V.partICarrier (V.source g) T s) :
    partIComparisonCarrier (v := V.target g) m (partISortMap g s) (partIState g A.val s x) =
      partIState g B.val s (partIComparisonCarrier (v := V.source g) m s x) := by
  cases s with
  | none => rfl
  | some s => exact (V.component g s.down).comm m x

private theorem wordCarrier_comm (m : SemanticComparison A.val B.val)
    (T : Type u) [CommRing T] [Algebra R T]
    {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.PartISort a) (x : V.partICarrier a T s) :
    partIComparisonCarrier (v := b) m ((I.wordInterpretation p).onSort s)
      (I.wordCarrierMap c A p s x) =
    I.wordCarrierMap c B p s (partIComparisonCarrier (v := a) m s x) := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    exact (generatorCarrier_comm I c m T g ((I.wordInterpretation p).onSort s)
      (I.wordCarrierMap c A p s x)).trans
      (congrArg (partIState g B.val ((I.wordInterpretation p).onSort s)) ih)

/-- The genuine original vertex isomorphisms commute with each full
original word state map. -/
theorem vertexModelIso_square (m : SemanticComparison A.val B.val)
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.WordSquare c T p (I.vertexModelIso c m a T).hom (I.vertexModelIso c m b T).hom := by
  unfold WordSquare
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, Interpretation.pullback_map_apply]
  change partIComparisonCarrier (v := b) m ((I.wordInterpretation p).onSort s)
      ((I.wordStructureMap c A p (T := T)).onSort s x) =
    (I.wordStructureMap c B p (T := T)).onSort s (partIComparisonCarrier (v := a) m s x)
  rw [I.wordStructureMap_onSort c A p, I.wordStructureMap_onSort c B p]
  exact I.wordCarrier_comm c m T p s x

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
