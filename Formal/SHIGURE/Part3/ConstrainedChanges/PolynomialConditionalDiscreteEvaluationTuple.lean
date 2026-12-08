import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # A family of values from one comparison category gives a tuple evaluation -/

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

/-- Take the given comparisons of the scalar evaluations componentwise.
All coordinates are read from the same object and from the same map. -/
def discreteEvaluationTuple {C E J : Type*} [Category C] (evaluation : J → C ⥤ Discrete E) :
    C ⥤ Discrete (J → E) where
  obj x := Discrete.mk fun j => ((evaluation j).obj x).as
  map f := eqToHom (congrArg Discrete.mk
    (funext fun j => Discrete.eq_of_hom ((evaluation j).map f)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The tuple records each of the original scalar object values. -/
theorem discreteEvaluationTuple_entry {C E J : Type*} [Category C] (evaluation : J → C ⥤ Discrete E)
    (x : C) (j : J) :
    ((discreteEvaluationTuple evaluation).obj x).as j = ((evaluation j).obj x).as :=
  rfl

end SHIGURE.ConstrainedChanges
