import Formal.SHIGURE.Part4.Ariadne.CarriedData

/-! # All general fixed identifications from the conditional family in Proposition 11.5a

## Implementation notes

Reading the first component of the triple functor gives precisely the
already established recovery of physical repairs. Cancelling the equivalence
which forgets the presentation therefore proves essential surjectivity as
well as full faithfulness, without choosing an origin for any diagram.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
open CategoryTheory.Limits SemanticChanges ConstrainedChanges
attribute [local instance] output

namespace Carried

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Transport the comparison by the recorded changes on its two endpoints. -/
def triples : Recorded H L S ⥤ Moved H L S where
  obj := triple
  map {A B} f :=
    MovedHom.fromBeta (triple A) (triple B) ((recordedRecovery H L S).functor.map f)
  map_id A := MovedHom.ext ((recordedRecovery H L S).functor.map_id A)
  map_comp f g := MovedHom.ext ((recordedRecovery H L S).functor.map_comp f g)

/-- The physical component of the triple is exactly the original recovery functor. -/
theorem triples_original :
    triples H L S ⋙ (recordEquivalence H L S).inverse = (recordedRecovery H L S).functor := rfl

/-- Every general triple and every pair of comparisons are recovered up to equivalence. -/
theorem triples_isEquivalence : (triples H L S).IsEquivalence := by
  letI : (triples H L S ⋙ (recordEquivalence H L S).inverse).IsEquivalence := by
    rw [triples_original]
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (recordEquivalence H L S).inverse

/-- Equivalence with the groupoid of triples carrying general fixed identifications. -/
def tripleEquivalence : Recorded H L S ≌ Moved H L S :=
  letI := triples_isEquivalence H L S
  (triples H L S).asEquivalence

/-- The physical half of the pair uses precisely the original vertex parameters. -/
theorem beta_app {A B : Recorded H L S} (f : A ⟶ B) (x : V) :
    ((triples H L S).map f).beta.app x = R.vertical ((comparison f).offset x) := rfl

/-- The recorded isomorphism uses the same kernel elements as the change of coordinates. -/
theorem theta_app (A : Recorded H L S) (x : V) :
    (triple A).changeIso.hom.app (Shape.vertex K x) = R.act (shift A x) := rfl

/-- The fixed natural identification realizes the inverse coordinate change. -/
theorem alpha_app (A : Recorded H L S) (h : L.P.Fixed H) (x : L.P.Point) :
    ((triple A).identification h).hom.app (Shape.vertex L.P.skeleton x) =
      R.act (alpha A x) :=
  (triple A).identification_app h x

end Carried
end ActionRule
end SHIGURE.Ariadne
