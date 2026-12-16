import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLocality
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentEquivalence

/-! # The set-valued conditional fiber of Construction 8.8

## Implementation notes

Use the original subset as a type of allowed values. In a discrete
groupoid the descent equivalence on values amounts to a bijection.
Restrict this bijection by the membership test, so the resulting
transport has exactly the two legs of the original conditional map.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory CategoryTheory.Limits ConstrainedChanges Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
  {M : Type m} {N : Type n}
  {R : C ⥤ D} {T : A ⥤ B}
  {F : C ⥤ A} {G : D ⥤ B}
  (e : R ⋙ G ≅ F ⋙ T) {a : A} {b : B} (δ : T.obj a ≅ b)
  {E : EndpointFiber F a ⥤ Discrete M} {E' : EndpointFiber G b ⥤ Discrete N}
  (s : M ≃ N) (V : Set M) (W : Set N) (test : ∀ x, x ∈ V ↔ s x ∈ W)
  (z : MarkedDescent.restrict e δ ⋙ E' ≅ E ⋙ (Discrete.equivalence s).functor)

include test in
/-- A bijection with compatible local values and a membership test give
semantic locality in discrete groupoids. -/
theorem discrete_local : Local (Discrete.equivalence s).functor
    (fun x => x.as ∈ V) (fun x => x.as ∈ W) where
  records := inferInstance
  transport f h := (Discrete.eq_of_hom f.hom) ▸ h
  test x := test x.as

/-- The restriction on allowed values is itself a descent equivalence. -/
abbrev subset : Discrete V ≌ Discrete W :=
  Discrete.equivalence (s.subtypeEquiv test)

/-- Effective descent for the Chapter 8 functor of Equation (8.1), with no
independence requirement on the evaluation of the endpoint identification. -/
theorem discrete_equiv [R.IsEquivalence] [T.Full] [T.Faithful] :
    (conditionalFiberMap R T e a b δ s V W (fun x => (test x).mp) E E' z).IsEquivalence := by
  letI := MarkedDescent.isEquivalence e δ
  exact effective z (show (subset s V W test).functor ⋙
    Discrete.functor (fun x : W => Discrete.mk x.val) ≅
      Discrete.functor (fun x : V => Discrete.mk x.val) ⋙
        (Discrete.equivalence s).functor from Iso.refl _)

end SHIGURE.EvaluatedDescent
