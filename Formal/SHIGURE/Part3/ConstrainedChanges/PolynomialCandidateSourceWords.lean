import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceGeneratorStates
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Actual named model arrows for complete original words -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (c : k →+* R) (A : SemanticObject I.generator.presentation c)

/-- The actual named candidate model at an original vertex. -/
abbrev modelAt (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :=
  I.generator.modelAt (T := T) c A v

private def retarget {v : Fin V.vertexCount} {X Y Z : SHIGURE.Structure (S.namedTheory v).signature}
    (same : Y = Z) (f : StructureMap X Y) : StructureMap X Z :=
  same ▸ f

private theorem retarget_onSort {v : Fin V.vertexCount} {X Y Z : SHIGURE.Structure (S.namedTheory v).signature}
    (same : Y = Z) (f : StructureMap X Y) : HEq (retarget same f).onSort f.onSort := by
  cases same
  rfl

private theorem snocTarget {a : Fin V.vertexCount} (g : Fin V.generatorCount)
    (p : V.Word a (V.source g)) :
    let u := I.wordInterpretation p
    let v := I.generator.interpretation g (I.derivations g)
    let M := I.modelAt c A (V.target g) T
    ((I.wordInterpretation (.snoc g p)).pullbackModel M).obj =
      (u.pullbackModel (v.pullbackModel M)).obj := by
  let u := I.wordInterpretation p
  let v := I.generator.interpretation g (I.derivations g)
  let M := I.modelAt c A (V.target g) T
  exact congrArg (fun F : SHIGURE.Model (S.namedTheory (V.target g)) ⥤
    SHIGURE.Model (S.namedTheory a) => (F.obj M).obj) (Interpretation.pullback_comp v u)

private def snocStructureMap {a : Fin V.vertexCount} (g : Fin V.generatorCount)
    (p : V.Word a (V.source g))
    (first : StructureMap (I.modelAt c A a T).obj
      ((I.wordInterpretation p).pullbackModel (I.modelAt c A (V.source g) T)).obj) :
    let u := I.wordInterpretation p
    let v := I.generator.interpretation g (I.derivations g)
    let M := I.modelAt c A (V.target g) T
    StructureMap (I.modelAt c A a T).obj (u.pullbackModel (v.pullbackModel M)).obj :=
  ((I.wordInterpretation p).pullbackStructureMap (I.generatorModelHom g c A (T := T))).comp first

/-- The genuine structure map into the full named pullback along an original
written word, obtained by composing the actual original state morphisms. -/
def wordStructureMap {a : Fin V.vertexCount} :
    ∀ {b} (p : V.Word a b), StructureMap (I.modelAt c A a T).obj
      ((I.wordInterpretation p).pullbackModel (I.modelAt c A b T)).obj
  | _, .nil => by
    let M := I.modelAt c A a T
    have same : ((Interpretation.identity (S.namedTheory a)).pullbackModel M).obj = M.obj :=
      congrArg (fun F : SHIGURE.Model (S.namedTheory a) ⥤ SHIGURE.Model (S.namedTheory a) =>
        (F.obj M).obj) (Interpretation.pullback_identity _)
    exact retarget same.symm (StructureMap.id M.obj)
  | _, .snoc g p =>
    retarget (I.snocTarget c A (T := T) g p).symm (I.snocStructureMap c A g p (wordStructureMap p))

/-- The coefficient sort is sent identically, and each vector sort uses the
successive original matrices along the word. -/
def wordCarrierMap {a : Fin V.vertexCount} :
    ∀ {b} (p : V.Word a b) (s : V.PartISort a),
      V.partICarrier a T s → V.partICarrier b T ((I.wordInterpretation p).onSort s)
  | _, .nil, _, x => x
  | _, .snoc g p, s, x =>
    partIState g A.val ((I.wordInterpretation p).onSort s) (wordCarrierMap p s x)

/-- The full named structure map uses exactly those carrier functions. -/
theorem wordStructureMap_onSort {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordStructureMap c A p (T := T)).onSort = I.wordCarrierMap c A p (T := T) := by
  induction p with
  | nil =>
    rw [wordStructureMap]
    exact eq_of_heq (retarget_onSort _ _)
  | snoc g p ih =>
    let same := (I.snocTarget c A (T := T) g p).symm
    let middle := I.snocStructureMap c A g p (I.wordStructureMap c A p (T := T))
    have unchanged : (retarget same middle).onSort = middle.onSort :=
      eq_of_heq (retarget_onSort same middle)
    rw [wordStructureMap]
    change (retarget same middle).onSort = _
    refine unchanged.trans ?_
    funext s x
    change partIState g A.val ((I.wordInterpretation p).onSort s)
      ((I.wordStructureMap c A p (T := T)).onSort s x) =
        partIState g A.val ((I.wordInterpretation p).onSort s) (I.wordCarrierMap c A p (T := T) s x)
    rw [ih]

/-- The word acts as a morphism of actual named models into its own
interpretation pullback. -/
def wordModelHom {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.modelAt c A a T ⟶ (I.wordInterpretation p).pullbackModel (I.modelAt c A b T) :=
  ObjectProperty.homMk (I.wordStructureMap c A p)

/-- The actual rule system supplies a full original named model morphism
along every word of the same input. -/
def actualWordModelHom (x : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    let A := (PolynomialRules.actualEvaluation I.generator.presentation c).obj x
    I.modelAt c A a T ⟶ (I.wordInterpretation p).pullbackModel (I.modelAt c A b T) :=
  I.wordModelHom c ((PolynomialRules.actualEvaluation I.generator.presentation c).obj x) p

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
