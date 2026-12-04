import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceWords
import Formal.SHIGURE.Part1.TotalModels

/-! # Original named models and their words in the actual total category -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (c : k →+* R) (A : SemanticObject I.generator.presentation c)

/-- The actual named model at a vertex, regarded as an object of the total
category of theories and their models. -/
def totalVertex (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] : TotalModel.{u} :=
  TotalModel.ofModel (S.namedTheory v) (I.modelAt c A v T)

/-- The actual original word in the total category has its genuine theory
arrow and the full model morphism into that arrow's pullback. -/
def totalWord {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.totalVertex c A a T ⟶ I.totalVertex c A b T :=
  TotalModel.homMk (SHIGURE.Theory.ofInterpretation (I.wordInterpretation p)) (I.wordModelHom c A p)

/-- A total arrow is determined by its original theory and the functions of
its state map. Heterogeneous equality only accounts for the target reindexing. -/
theorem totalHom_ext_state {X Y : TotalModel.{u}} {f g : X ⟶ Y}
    (theory : TotalModel.theory f = TotalModel.theory g)
    (component : ∀ s (x : X.fiber.obj.carrier s),
      HEq ((TotalModel.state f).hom.onSort s x) ((TotalModel.state g).hom.onSort s x)) :
    f = g := by
  obtain ⟨f, stateF⟩ := f
  obtain ⟨g, stateG⟩ := g
  change f = g at theory
  subst g
  have same : stateF = stateG := by
    apply Model.hom_ext
    intro s x
    exact eq_of_heq (component s x)
  subst stateG
  rfl

private theorem heq_cast {X Y : Type u} (same : X = Y) (x : X) : HEq (cast same x) x := by
  cases same
  rfl

/-- The empty word is the total-category identity, including the actual
identity pullback comparison. -/
theorem totalWord_nil (a : Fin V.vertexCount) :
    I.totalWord c A (.nil : V.Word a a) = 𝟙 (I.totalVertex c A a T) := by
  apply totalHom_ext_state
  · exact SHIGURE.Theory.ofInterpretation_id (S.namedTheory a)
  · intro s x
    rw [TotalModel.state_id, Model.eqToHom_apply]
    change HEq ((I.wordStructureMap c A (.nil : V.Word a a)).onSort s x) (cast _ x)
    rw [I.wordStructureMap_onSort]
    exact (heq_cast _ x).symm

/-- Extending a word is composition in the actual total category. The
pullback comparison transports only along the equality of the carriers. -/
theorem totalWord_snoc {a : Fin V.vertexCount} (g : Fin V.generatorCount) (p : V.Word a (V.source g)) :
    I.totalWord c A (T := T) (.snoc g p) =
      I.totalWord c A (T := T) p ≫
        I.totalWord c A (T := T) (.snoc g (.nil : V.Word (V.source g) (V.source g))) := by
  apply totalHom_ext_state
  · rw [TotalModel.theory_comp]
    change SHIGURE.Theory.ofInterpretation (I.wordInterpretation (.snoc g p)) =
      SHIGURE.Theory.ofInterpretation (I.wordInterpretation p) ≫
      SHIGURE.Theory.ofInterpretation
        (I.wordInterpretation (.snoc g (.nil : V.Word (V.source g) (V.source g))))
    simp only [wordInterpretation, composeInterpretation, ← SHIGURE.Theory.ofInterpretation_comp,
      SHIGURE.Theory.ofInterpretation_id, Category.id_comp]
  · intro s x
    rw [TotalModel.state_comp, Model.comp_apply, Model.comp_apply, Model.eqToHom_apply]
    change HEq ((I.wordStructureMap c A (.snoc g p)).onSort s x)
      (cast _ (((I.wordInterpretation p).pullback.map
        (I.wordModelHom c A (.snoc g (.nil : V.Word (V.source g) (V.source g))))).hom.onSort s
          ((I.wordStructureMap c A p).onSort s x)))
    rw [Interpretation.pullback_map_apply, I.wordStructureMap_onSort,
      I.wordStructureMap_onSort]
    change HEq (I.wordCarrierMap c A (.snoc g p) s x)
      (cast _ ((I.wordStructureMap c A (.snoc g (.nil : V.Word (V.source g) (V.source g)))).onSort
        ((I.wordInterpretation p).onSort s) (I.wordCarrierMap c A p s x)))
    rw [I.wordStructureMap_onSort]
    exact (heq_cast _ _).symm

/-- The original generator graph in the total category of genuine named
models. -/
def totalEdges (T : Type u) [CommRing T] [Algebra R T] : IndexVertex V ⥤q TotalModel.{u} where
  obj v := I.totalVertex c A v.val T
  map e := match e with
    | .named g => I.totalWord c A (.snoc g (.nil : V.Word (V.source g) (V.source g)))

/-- Free path evaluation is the actual named word, with all its state
maps and its original proof-theoretic composite. -/
theorem totalEdges_map_word {a b : Fin V.vertexCount} (p : V.Word a b) :
    (Paths.lift (I.totalEdges c A T)).map p.indexPath = I.totalWord c A p := by
  induction p with
  | nil => exact (I.totalWord_nil c A a (T := T)).symm
  | snoc g p ih =>
    rw [Word.indexPath, Paths.lift_cons, ih]
    exact (I.totalWord_snoc c A g p (T := T)).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
