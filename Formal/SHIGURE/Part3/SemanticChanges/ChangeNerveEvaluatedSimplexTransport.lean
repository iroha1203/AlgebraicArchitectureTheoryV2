import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplex

/-! # Ordinal naturality of entire evaluated path transports -/

universe u v w z a b c d

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {X : ℕ → Type a} [∀ n, Category.{b} (X n)]
  {Y : ℕ → Type c} [∀ n, Category.{d} (Y n)]
  (E : ∀ n, X n ≌ ChangeNerveGroupoid C n) (E' : ∀ n, Y n ≌ ChangeNerveGroupoid D n)
  (F : C ⥤ D) (L : ∀ n, X n ⥤ Y n)
  (evaluation : ∀ n, L n ⋙ (E' n).functor ≅ (E n).functor ⋙ changeNerveMap F n)

/-- Combine source reindexing with the given comparison in the reindexed degree to form the first
route in Theorem 7.7. -/
private def reindexThenTransport {m n : SimplexCategory} (θ : m ⟶ n) :=
  EvaluatedTransport.paste (evaluatedSimplexMap_evaluation E θ) (evaluation m.len)

/-- Paste the given transport comparison with target reindexing to obtain the other side of the
Theorem 7.7 square. -/
private def transportThenReindex {m n : SimplexCategory} (θ : m ⟶ n) :=
  EvaluatedTransport.paste (evaluation n.len) (evaluatedSimplexMap_evaluation E' θ)

/-- Every face and degeneracy commute with the actual raw transport, with
the comparison determined by evaluation of the full original paths. -/
def evaluatedSimplexMap_naturality {m n : SimplexCategory} (θ : m ⟶ n) :
    evaluatedSimplexMap E θ ⋙ L m.len ≅ L n.len ⋙ evaluatedSimplexMap E' θ :=
  EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (E' m.len).functor)
    (reindexThenTransport E E' F L evaluation θ) (transportThenReindex E E' F L evaluation θ)
    (eqToIso (changeNerveMap_simplex F θ).symm)

/-- The naturality comparison reads the original semantic commutative square. -/
theorem evaluatedSimplexMap_naturality_paste {m n : SimplexCategory} (θ : m ⟶ n) :
    Functor.isoWhiskerRight (evaluatedSimplexMap_naturality E E' F L evaluation θ)
        (E' m.len).functor ≪≫ transportThenReindex E E' F L evaluation θ =
      reindexThenTransport E E' F L evaluation θ ≪≫
        Functor.isoWhiskerLeft (E n.len).functor
          (eqToIso (changeNerveMap_simplex F θ).symm) :=
  EvaluatedTransport.lift_paste (Functor.FullyFaithful.ofFullyFaithful (E' m.len).functor)
    (reindexThenTransport E E' F L evaluation θ) (transportThenReindex E E' F L evaluation θ)
    (eqToIso (changeNerveMap_simplex F θ).symm)

end SHIGURE.SemanticChanges
