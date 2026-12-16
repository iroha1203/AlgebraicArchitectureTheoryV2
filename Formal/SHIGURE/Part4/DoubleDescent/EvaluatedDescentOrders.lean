import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentConditional

/-! # Comparing the orders of conditional descent in Theorem 10.8

## Implementation notes

Test uniqueness on the original records and values, forgetting the
proofs of membership and the marks only after constructing the comparison
in the conditional groupoid. Thus both equations compare with the
original exchanges of Theorem 10.6.
-/

noncomputable section
namespace SHIGURE.EvaluatedDescent
open CategoryTheory CategoryTheory.Limits ConstrainedChanges Reconstruction
universe u v w t i j k l m n p q
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
  {M : Type m} [Groupoid.{n} M] {N : Type p} [Groupoid.{q} N]
  {P : ObjectProperty C} {Q : ObjectProperty D}
  {V : ObjectProperty M} {W : ObjectProperty N}
  {R : C ⥤ D} {S : M ⥤ N} {T : A ⥤ B}
  (h : Local R P Q) (k : Local S V W)
  {F : P.FullSubcategory ⥤ A} {G : Q.FullSubcategory ⥤ B}
  (e : h.allowed ⋙ G ≅ F ⋙ T) {a : A} {b : B} (δ : T.obj a ≅ b)
  {E : EndpointFiber F a ⥤ M} {E' : EndpointFiber G b ⥤ N}
  (z : MarkedDescent.restrict e δ ⋙ E' ≅ E ⋙ S)
  [T.Full] [T.Faithful] (U U' : ∀ X, Lift R X) (L L' : ∀ X, Lift S X)
attribute [local instance] conditional_equiv

/-- The full natural exchange in the conditional fiber. -/
def conditionalXi :
    Reconstruction.functor (conditionalOrder h k e δ z U L) ≅
      Reconstruction.functor (conditionalOrder h k e δ z U' L') :=
  comparison (conditionalOrder h k e δ z U L) (conditionalOrder h k e δ z U' L')

variable (X : CategoricalPullback E' W.ι)

/-- The raw record comparison before admissibility and endpoint marking. -/
theorem raw :
    letI := h.records
    ((conditionalXi h k e δ z U U' L L').hom.app X).fst.fst.hom =
      (comparison U U').hom.app X.fst.fst.obj := by
  letI := h.records
  apply (U X.fst.fst.obj).xi_unique (U' X.fst.fst.obj)
  exact congrArg (fun f : (conditional h k e δ z).obj
    (conditionalOrder h k e δ z U L X).obj ⟶ X => f.fst.fst.hom)
    ((conditionalOrder h k e δ z U L X).xi_comm (conditionalOrder h k e δ z U' L' X))

/-- The raw value comparison before the test for membership. -/
theorem evaluated :
    letI := k.records
    ((conditionalXi h k e δ z U U' L L').hom.app X).snd.hom =
      (comparison L L').hom.app X.snd.obj := by
  letI := k.records
  apply (L X.snd.obj).xi_unique (L' X.snd.obj)
  exact congrArg (fun f : (conditional h k e δ z).obj
    (conditionalOrder h k e δ z U L X).obj ⟶ X => f.snd.hom)
    ((conditionalOrder h k e δ z U L X).xi_comm (conditionalOrder h k e δ z U' L' X))

/-- Exchange preserves the endpoint identification used as input to evaluation. -/
theorem endpoint :
    F.map ((conditionalXi h k e δ z U U' L L').hom.app X).fst.fst ≫
      (conditionalOrder h k e δ z U' L' X).obj.fst.iso.hom =
        (conditionalOrder h k e δ z U L X).obj.fst.iso.hom :=
  endpointFiber_hom_condition F a ((conditionalXi h k e δ z U U' L L').hom.app X).fst

end SHIGURE.EvaluatedDescent
