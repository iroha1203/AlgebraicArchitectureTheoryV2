import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexComparison

/-! # A two-step transport compared with a direct transport

## Implementation notes

Keep the successive nerve maps visible in the left evaluation. Expanding
their composite at a concrete model category would repeat the comparison
of postcomposition functors. The same equation applies to Tensor and
polynomial path presentations.
-/

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

section Composite

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  {X Y : ℕ → Type*} [∀ n, Category* (X n)] [∀ n, Category* (Y n)]
  (source : ∀ n, X n ≌ ChangeNerveGroupoid A n) (target : ∀ n, Y n ≌ ChangeNerveGroupoid C n)
  (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C) (L R : ∀ n, X n ⥤ Y n)
  (left : ∀ n, L n ⋙ (target n).functor ≅ (source n).functor ⋙ (changeNerveMap F n ⋙ changeNerveMap G n))
  (right : ∀ n, R n ⋙ (target n).functor ≅ (source n).functor ⋙ changeNerveMap H n)

/-- The ordinal law for a pasted route compared with a single transport. -/
def EvaluatedTransportCompositeSimplexLaw (χ : ∀ n, L n ≅ R n)
    {m n : SimplexCategory} (θ : m ⟶ n) : Prop :=
  EvaluatedTransportComparisonSimplexLaw source target (F := F ⋙ G) (G := H) L R left right χ θ

/-- The two pasted comparison components on a selected path. Their common
endpoints are given by the same raw reindexing and coefficient transports. -/
def evaluatedTransportCompositeSimplexComponents (χ : ∀ n, L n ≅ R n)
    {m n : SimplexCategory} (θ : m ⟶ n) (x : X n.len) :
    let first := (evaluatedSimplexMap source θ ⋙ L m.len).obj x
    let last := (R n.len ⋙ evaluatedSimplexMap target θ).obj x
    (first ⟶ last) × (first ⟶ last) :=
  ⟨(evaluatedSimplexMap_naturality source target (F ⋙ G) L left θ ≪≫
      Functor.isoWhiskerRight (χ n.len) (evaluatedSimplexMap target θ)).hom.app x,
    (Functor.isoWhiskerLeft (evaluatedSimplexMap source θ) (χ m.len) ≪≫
      evaluatedSimplexMap_naturality source target H R right θ).hom.app x⟩

variable {source target F G H L R left right} in
/-- Evaluate an equality of complete pastings at one original raw path. -/
theorem EvaluatedTransportCompositeSimplexLaw.components {χ : ∀ n, L n ≅ R n}
    {m n : SimplexCategory} {θ : m ⟶ n}
    (comparison : EvaluatedTransportCompositeSimplexLaw source target F G H L R left right χ θ)
    (x : X n.len) :
    (evaluatedTransportCompositeSimplexComponents source target F G H L R left right χ θ x).1 =
      (evaluatedTransportCompositeSimplexComponents source target F G H L R left right χ θ x).2 :=
  NatTrans.congr_app (congrArg Iso.hom comparison) x

/-- Theorem 7.7. The comparison lifted from two successive transports
to one direct transport commutes with every ordinal operation. -/
theorem evaluatedTransportComposite_simplex (χ : F ⋙ G ≅ H) {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportCompositeSimplexLaw source target F G H L R left right
      (fun r => EvaluatedTransport.lift (Functor.FullyFaithful.ofFullyFaithful (target r).functor)
        (left r) (right r) (changeNerveMapIso χ r)) θ :=
  evaluatedTransportComparison_simplex source target χ L R left right θ

end Composite

end SHIGURE.SemanticChanges
