import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentDiscrete

/-! # Exchange with the original discrete witness of Equation (8.1)

## Implementation notes

The unique witness is obtained from the equivalence on subsets.
Only the reconstruction on the record side varies with the order.
Projecting the local identification triangle to records gives the
same exchange even when evaluation uses the chosen marking.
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
  [R.IsEquivalence] [T.Full] [T.Faithful]

/-- Preserve a chosen record reconstruction in the discrete two-fiber product. -/
def discreteOrder (U : ∀ X, Lift R X) (X : ConditionalFiber G b E' W) :
    Lift (conditionalFiberMap R T e a b δ s V W (fun x => (test x).mp) E E' z) X :=
  recover z (show (subset s V W test).functor ⋙
    Discrete.functor (fun x : W => Discrete.mk x.val) ≅
      Discrete.functor (fun x : V => Discrete.mk x.val) ⋙
        (Discrete.equivalence s).functor from Iso.refl _)
    X (MarkedDescent.recover e δ X.fst (U X.fst.fst)) (choose _ X.snd)

variable (U U' : ∀ X, Lift R X)

/-- Natural exchange in the actual Chapter 8 conditional groupoid. -/
def discreteXi :
    letI := discrete_equiv e δ s V W test z
    Reconstruction.functor (discreteOrder e δ s V W test z U) ≅
      Reconstruction.functor (discreteOrder e δ s V W test z U') :=
  letI := discrete_equiv e δ s V W test z
  comparison (discreteOrder e δ s V W test z U) (discreteOrder e δ s V W test z U')

variable (X : ConditionalFiber G b E' W)

/-- Exchange on underlying admissible records is unchanged. -/
theorem discrete_record :
    ((discreteXi e δ s V W test z U U').hom.app X).fst.fst =
      (comparison U U').hom.app X.fst.fst := by
  letI := discrete_equiv e δ s V W test z
  apply (U X.fst.fst).xi_unique (U' X.fst.fst)
  exact congrArg (fun f : (conditionalFiberMap R T e a b δ s V W (fun x => (test x).mp)
    E E' z).obj (discreteOrder e δ s V W test z U X).obj ⟶ X => f.fst.fst)
    ((discreteOrder e δ s V W test z U X).xi_comm (discreteOrder e δ s V W test z U' X))

/-- Both the endpoint equation and the equality of the witnesses are retained. -/
theorem discrete_fixed :
    F.map ((comparison U U').hom.app X.fst.fst) ≫
      (discreteOrder e δ s V W test z U' X).obj.fst.iso.hom =
      (discreteOrder e δ s V W test z U X).obj.fst.iso.hom ∧
    (discreteOrder e δ s V W test z U X).obj.snd.as =
      (discreteOrder e δ s V W test z U' X).obj.snd.as := by
  rw [← discrete_record e δ s V W test z U U' X]
  exact conditionalFiber_comparison F a E V ((discreteXi e δ s V W test z U U').hom.app X)

end SHIGURE.EvaluatedDescent
