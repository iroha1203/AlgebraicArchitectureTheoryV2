import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEdge

/-! # The geometric unit and triple tests of Theorem 10.6

## Implementation notes

The identity restrictions on the diagonal still use the coefficient
pseudofunctor. On triples, choose the fiber product over the middle
chart so that both successive transitions restrict to the same test.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w c d e l
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- One test for each ordered triple of coefficient charts. -/
abbrev triples (z : ι × ι × ι) := pairwiseTriple f z.1 z.2.1 z.2.2

/-- The diagonal and the three projections of the middle fiber product. -/
def equations : Transition.Tests (source F f) (target F f)
    (Charts F U) (Charts F (triples f)) :=
  let i := fun z : ι × ι × ι => z.1
  let j := fun z : ι × ι × ι => z.2.1
  let k := fun z : ι × ι × ι => z.2.2
  let p := fun z => pairwiseTripleFirst f (i z) (j z) (k z)
  let q := fun z => pairwiseTripleMiddle f (i z) (j z) (k z)
  let r := fun z => pairwiseTripleLast f (i z) (j z) (k z)
  ⟨vertices F U id (fun _ => 𝟙 _),
    testEdge F f U id id (fun z => pullback.lift (𝟙 (U z)) (𝟙 (U z)) (by simp))
      (fun _ => 𝟙 _) (fun _ => 𝟙 _) (fun _ => pullback.lift_fst _ _ _)
        (fun _ => pullback.lift_snd _ _ _),
    vertices F (triples f) i p, vertices F (triples f) j q, vertices F (triples f) k r,
    testEdge F f (triples f) i j (fun z => pullback.fst
      (pullback.snd (f (i z)) (f (j z))) (pullback.fst (f (j z)) (f (k z))))
      p q (fun _ => rfl) (fun _ => rfl),
    testEdge F f (triples f) j k (fun z => pullback.snd
      (pullback.snd (f (i z)) (f (j z))) (pullback.fst (f (j z)) (f (k z))))
      q r (fun _ => pairwiseTriple_middle_eq _ _ _ _) (fun _ => rfl),
    testEdge F f (triples f) i k (fun z => pairwiseTripleOuter f (i z) (j z) (k z))
      p r (fun _ => pullback.lift_fst _ _ _) (fun _ => pullback.lift_snd _ _ _)⟩

/-- Exactly the two equations read by the original coefficient descent functor. -/
theorem equations_iff (A : Raw F f) :
    (equations F f).valid A ↔ valid F f A :=
  and_congr (show _ ↔ _ from ⟨fun h i => congrFun h i, fun h => funext h⟩)
    ⟨fun h i j k => congrFun h (i,j,k), fun h => funext fun z => h z.1 z.2.1 z.2.2⟩

end SHIGURE.CoeffPairs.Nerve
