import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Reindex

/-! # Coefficient change of the entire solution category

## Implementation notes

The joint base of Construction 20.5 has input isomorphisms and coefficient
arrows. For a change of coefficients, `K` acts on inputs and `s` specifies the
coefficient arrow at each input. Its naturality is precisely the square for
input isomorphisms. Factoring through the lift of each `s.app` carries this
square to the total solution category. Neither the coefficient map nor its
action on values has to be invertible.
-/

universe b h v u d e l n

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {U : Type b} [Category.{h} U] {I : Type d} [Category.{e} I]
  {J : Type l} [Category.{n} J]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u})
  [∀ a : U, IsGroupoid (F.obj ⟨a⟩)]

section Factor

variable (i : I ⥤ U) {z : Grothendieck F} {x y : Grothendieck (along F i)}

/-- Lift a factorization to the chosen input category. Keeping the prescribed
input arrow prevents loss of data even if the indexing map is nonfaithful. -/
def factorAlong (f : z ⟶ (includeAlong F i).obj x) (g : z ⟶ (includeAlong F i).obj y)
    (τ : x.base ⟶ y.base) (w : f.base ≫ i.map τ = g.base) : x ⟶ y :=
  ⟨τ, (factor f g (i.map τ) w).fiber⟩

/-- The factorization of a joint comparison still commutes before forgetting
which comparisons came from the given input category. -/
theorem comp_factorAlong (f : z ⟶ (includeAlong F i).obj x)
    (g : z ⟶ (includeAlong F i).obj y)
    (τ : x.base ⟶ y.base) (w : f.base ≫ i.map τ = g.base) :
    f ≫ (includeAlong F i).map (factorAlong F i f g τ w) = g :=
  comp_factor f g (i.map τ) w

/-- Cancellation over a chosen input arrow in the joint base. Used for the
identity, composite and coherence laws of Construction 20.5. -/
theorem cancel_along (f : z ⟶ (includeAlong F i).obj x) {g k : x ⟶ y}
    (e : g.base = k.base)
    (w : f ≫ (includeAlong F i).map g = f ≫ (includeAlong F i).map k) : g = k :=
  along_hom_ext F i e (cancel_over f (congrArg i.map e) w)

end Factor

variable {i : I ⥤ U} {j : J ⥤ U} (K : I ⥤ J) (s : i ⟶ K ⋙ j)

/-- Construction 20.5, coefficient transport applies the action on inputs
and the joint transport of records, identifications and permitted values. -/
@[simps]
def changeObj (x : Grothendieck (along F i)) : Grothendieck (along F j) :=
  ⟨K.obj x.base, (F.map (s.app x.base).toLoc).toFunctor.obj x.fiber⟩

/-- Canonical lift of the coefficient arrow through the joint projection. -/
def changeLift (x : Grothendieck (along F i)) :
    (includeAlong F i).obj x ⟶ (includeAlong F j).obj (changeObj F K s x) :=
  pushHom ((includeAlong F i).obj x) (s.app x.base)

/-- The coefficient image of a comparison over an input isomorphism is
the unique factor making the lifted coefficient square commute. -/
def changeArrow {x y : Grothendieck (along F i)} (f : x ⟶ y) :
    changeObj F K s x ⟶ changeObj F K s y :=
  factorAlong F j (changeLift F K s x)
    ((includeAlong F i).map f ≫ changeLift F K s y)
    (K.map f.base) (s.naturality f.base).symm

/-- The square describing change of coefficients on every solution
comparison. Its proof uses the compositor of the joint family. -/
theorem changeArrow_square {x y : Grothendieck (along F i)} (f : x ⟶ y) :
    changeLift F K s x ≫ (includeAlong F j).map (changeArrow F K s f) =
      (includeAlong F i).map f ≫ changeLift F K s y :=
  comp_factorAlong F j _ _ _ _

/-- Construction 20.5, coefficient change as a functor of the entire
categories. The arrow laws follow from uniqueness over the input square. -/
@[simps]
def coefficientChange : Grothendieck (along F i) ⥤ Grothendieck (along F j) where
  obj := changeObj F K s
  map := changeArrow F K s
  map_id x := by
    apply cancel_along F j (changeLift F K s x) (K.map_id x.base)
    rw [changeArrow_square, Functor.map_id, Category.id_comp, Functor.map_id, Category.comp_id]
  map_comp {x y z} f g := by
    apply cancel_along F j (changeLift F K s x) (K.map_comp f.base g.base)
    rw [changeArrow_square, Functor.map_comp, Functor.map_comp, ← Category.assoc,
      changeArrow_square, Category.assoc, Category.assoc, changeArrow_square]

/-- The comparison functor acts on input isomorphisms by exactly the
specified change of inputs, and on objects by the same functor K. -/
theorem coefficientChange_projection :
    coefficientChange F K s ⋙ Grothendieck.forget (along F j) =
      Grothendieck.forget (along F i) ⋙ K := rfl

/-- The lifts form a natural transformation of the joint solution diagrams.
This expresses the required commutation with input-isomorphism transport. -/
@[simps]
def coefficientSquare :
    includeAlong F i ⟶ coefficientChange F K s ⋙ includeAlong F j where
  app := changeLift F K s
  naturality _ _ f := (changeArrow_square F K s f).symm

end SHIGURE.SolutionFamily
