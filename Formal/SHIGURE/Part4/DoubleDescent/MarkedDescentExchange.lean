import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentEquivalence

/-! # Exchange before and after fixing the endpoint in Theorem 10.8

## Implementation notes

Use the given lifts on records in both orders, rather than choosing a
quasi-inverse for the marked comparison. Projecting the identification
triangle then characterizes the underlying exchange by uniqueness.
-/

noncomputable section
namespace SHIGURE.MarkedDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {F : C ⥤ M} {G : D ⥤ N} {R : C ⥤ D} {S : M ⥤ N}
  (e : R ⋙ G ≅ F ⋙ S) {a : M} {b : N} (δ : S.obj a ≅ b)
  [S.Full] [S.Faithful] [R.Full] [R.Faithful]
  (U V : ∀ X, Lift R X)

/-- The recovery order on records determines one on marked records. -/
def order (X : EndpointFiber G b) : Lift (restrict e δ) X :=
  recover e δ X (U X.fst)

attribute [local instance] full faithful

/-- The comparison of the two orders is natural in all marked comparisons. -/
def exchange : functor (order e δ U) ≅ functor (order e δ V) :=
  comparison (order e δ U) (order e δ V)

/-- Forgetting the endpoint identification gives precisely the exchange
of Theorem 10.6 for the underlying records. -/
theorem forget_exchange (X : EndpointFiber G b) :
    ((exchange e δ U V).hom.app X).fst = (comparison U V).hom.app X.fst := by
  apply (U X.fst).xi_unique (V X.fst)
  have h := ((order e δ U X).xi_comm (order e δ V X))
  exact congrArg (fun f : (restrict e δ).obj (order e δ U X).obj ⟶ X => f.fst) h

/-- The exchange on records intertwines the two recovered endpoint identifications. -/
theorem preserves_mark (X : EndpointFiber G b) :
    F.map ((comparison U V).hom.app X.fst) ≫ (mark e δ X (V X.fst)).hom =
      (mark e δ X (U X.fst)).hom := by
  rw [← forget_exchange e δ U V X]
  exact endpointFiber_hom_condition F a ((exchange e δ U V).hom.app X)

end SHIGURE.MarkedDescent
