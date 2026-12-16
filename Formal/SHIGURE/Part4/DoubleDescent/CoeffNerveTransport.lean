import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveSquare

/-! # Transport of the coefficient equations in Definition 10.4

## Implementation notes

Pull the overlap squares back to the diagonal and to the middle triple
fiber product. This keeps the pseudofunctor comparisons inside `pullHom`
and tests the unit only along the diagonal. Invertibility is needed only
to cancel the pullback of the first chart map on each of these domains.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}

/-- The coefficient unit and cocycle in `valid` survive the change of
local identifications used to exchange descent orders in Theorem 10.6. -/
theorem transport {A B : Raw F f} (e : A ≅ B) (h : valid F f A) : valid F f B := by
  have iso (i : ι) : IsIso (e.hom.app i) :=
    (Transition.forget (source F f) (target F f) ⋙
      Pi.eval (fun k => F.obj (.mk (op (U k)))) i).map_isIso e.hom
  refine ⟨?_, ?_⟩
  · intro i
    haveI := iso i
    apply (cancel_epi ((F.map (𝟙 (U i)).op.toLoc).toFunctor.map (e.hom.app i))).mp
    rw [pull_edge_naturality e.hom i i (pullback.lift (𝟙 (U i)) (𝟙 (U i)) (by simp))
      (𝟙 (U i)) (𝟙 (U i)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
      h.1 i, Category.id_comp, Category.comp_id]
  · intro i j k
    haveI := iso i
    apply (cancel_epi
      ((F.map (pairwiseTripleFirst f i j k).op.toLoc).toFunctor.map (e.hom.app i))).mp
    rw [← Category.assoc,
      pull_edge_naturality e.hom i j
        (pullback.fst (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleFirst f i j k) (pairwiseTripleMiddle f i j k) rfl rfl,
      Category.assoc,
      pull_edge_naturality e.hom j k
        (pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleMiddle f i j k) (pairwiseTripleLast f i j k)
        (pairwiseTriple_middle_eq f i j k) rfl,
      ← Category.assoc, h.2 i j k,
      pull_edge_naturality e.hom i k (pairwiseTripleOuter f i j k)
        (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]

end SHIGURE.CoeffPairs.Nerve
