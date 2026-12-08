import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Ordinal operations on paths presented by their actual evaluations

## Implementation notes

The ordinary nerve already defines every face and degeneracy, with strict
simplicial laws. Evaluate a presented path, apply that ordinal map, and recover
its path presentation by the inverse equivalence. This uses the original
endpoint isomorphisms and comparison maps, including at internal faces.
Defining the operations separately on chosen witnesses would duplicate the
composition and identity laws of the original category.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {C : Type u} [Category.{v} C]
  {X : ℕ → Type w} [∀ n, Category.{z} (X n)]
  (E : ∀ n, X n ≌ ChangeNerveGroupoid C n)

/-- Reindex the actual evaluated chain and recover its path presentation. -/
def evaluatedSimplexMap {m n : SimplexCategory} (θ : m ⟶ n) : X n.len ⥤ X m.len :=
  ((E n.len).functor ⋙ changeNerveSimplexMap C θ) ⋙ (E m.len).inverse

/-- Evaluation of each raw ordinal operation uses the actual nerve map. -/
def evaluatedSimplexMap_evaluation {m n : SimplexCategory} (θ : m ⟶ n) :
    evaluatedSimplexMap E θ ⋙ (E m.len).functor ≅
      (E n.len).functor ⋙ changeNerveSimplexMap C θ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (E m.len).counitIso ≪≫
    Functor.rightUnitor _

/-- The raw identity comparison reads the identity of the complete original chain. -/
def evaluatedSimplexMap_identity (n : SimplexCategory) :
    evaluatedSimplexMap E (𝟙 n) ≅ 𝟭 (X n.len) :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (E n.len).functor)
    (evaluatedSimplexMap_evaluation E (𝟙 n)) (EvaluatedTransport.unit (E n.len).functor)
    (eqToIso (changeNerveSimplexMap_id C n))

/-- Every simplicial relation lifts along the exact evaluation. This comparison
compares composites of full raw functors, including all path morphisms. -/
def evaluatedSimplexMap_composition {l m n : SimplexCategory} (θ : l ⟶ m) (φ : m ⟶ n) :
    evaluatedSimplexMap E φ ⋙ evaluatedSimplexMap E θ ≅ evaluatedSimplexMap E (θ ≫ φ) :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (E l.len).functor)
    (EvaluatedTransport.paste (evaluatedSimplexMap_evaluation E φ)
      (evaluatedSimplexMap_evaluation E θ))
    (evaluatedSimplexMap_evaluation E (θ ≫ φ))
    (eqToIso (changeNerveSimplexMap_comp C θ φ).symm)

/-- Both endpoints of a raw ordinal operation compare by the actual
evaluation counit. Between them the edge is the original selected long edge. -/
theorem evaluatedSimplexMap_edge {m n : SimplexCategory} (θ : m ⟶ n)
    (x : X n.len) (i j : Fin (m.len + 1)) (h : i ≤ j) :
    let comparison := (evaluatedSimplexMap_evaluation E θ).hom.app x
    changeNerveEdge ((E m.len).functor.obj ((evaluatedSimplexMap E θ).obj x)) i j h ≫
        (comparison.iso.app j).hom =
      (comparison.iso.app i).hom ≫
        changeNerveEdge ((E n.len).functor.obj x) (θ.toOrderHom i) (θ.toOrderHom j)
          (θ.toOrderHom.monotone h) := by
  dsimp only
  exact changeNerveEdge_comparison (C := C) ((evaluatedSimplexMap_evaluation E θ).hom.app x) i j h

end SHIGURE.SemanticChanges
