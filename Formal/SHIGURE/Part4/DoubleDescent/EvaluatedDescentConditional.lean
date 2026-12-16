import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLocality
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentExchange
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentExchange

/-! # Conditional descent with groupoid-valued evaluations in Theorem 10.8

## Implementation notes

The first comparison restricts the admissible records, then inserts
the chosen identification of the endpoint. The evaluation functor
is defined on that fiber and can therefore depend on the identification.
Form the second two-fiber product with the actual full inclusion.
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

/-- Equation (8.1) with the full comparison groupoid of Definition 10.7. -/
def conditional : CategoricalPullback E V.ι ⥤ CategoricalPullback E' W.ι :=
  restrict z (show k.allowed ⋙ W.ι ≅ V.ι ⋙ S from Iso.refl _)

variable [T.Full] [T.Faithful]

/-- Locality of admissibility and of evaluations suffices for effective
descent of all conditional objects and comparisons, for either endpoint. -/
theorem conditional_equiv : (conditional h k e δ z).IsEquivalence := by
  letI := h.effective
  letI := k.effective
  letI := k.records
  letI := MarkedDescent.isEquivalence e δ
  exact effective z (show k.allowed ⋙ W.ι ≅ V.ι ⋙ S from Iso.refl _)

/-- Recover a conditional object with prescribed orders on both raw records and values. -/
def conditionalOrder (U : ∀ X, Lift R X) (L : ∀ X, Lift S X) (X : CategoricalPullback E' W.ι) :
    Lift (conditional h k e δ z) X := by
  letI := k.records
  exact order z (show k.allowed ⋙ W.ι ≅ V.ι ⋙ S from Iso.refl _)
    (MarkedDescent.order e δ (h.recover U)) (k.recover L) X

end SHIGURE.EvaluatedDescent
