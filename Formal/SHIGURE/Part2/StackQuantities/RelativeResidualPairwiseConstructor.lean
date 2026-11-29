import Formal.SHIGURE.Part2.Schemes.FppfPairwiseMonoCoherence

/-! # Pairwise descent construction from original monic embeddings -/
noncomputable section
namespace SHIGURE.SchemeDescent
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pseudofunctor
universe t u v a b

/-- Original pairwise source isomorphisms acquire unit and cocycle from
compatible monic component and actual triple embeddings. -/
def pairwiseDescentDataOfMonicEmbedding {C : Type u} [Category.{v} C] [HasPullbacks C]
    {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
    {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
    (M : ∀ i, Q.obj (.mk (op (U i))))
    (θ : ∀ i j, (Q.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.obj (M i) ≅
      (Q.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.obj (M j))
    (E : Q.DescentData f) (m : ∀ i, M i ⟶ E.obj i)
    (comm : ∀ i j, (Q.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
        (descentOverlapIso E i j).hom =
      (θ i j).hom ≫ (Q.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j))
    (mono : ∀ i, Mono (m i))
    (tripleMono : ∀ i j k, Mono
      ((Q.map (pairwiseTripleLast f i j k).op.toLoc).toFunctor.map (m k))) :
    PairwiseDescentData Q f where
  obj := M
  overlap := θ
  unit i := by
    letI : ∀ i, Mono (m i) := mono
    exact pairwiseUnit_of_mono_embedding M θ E m comm i
  cocycle i j k := by
    letI := tripleMono i j k
    exact pairwiseCocycle_of_mono_embedding M θ E m comm i j k

end SHIGURE.SchemeDescent
