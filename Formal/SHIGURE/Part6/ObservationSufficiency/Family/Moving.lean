import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Evaluation
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Projection

/-! # All solutions with varying admissibility rules

## Implementation notes

The total category in Construction 20.5 is mathlib's Grothendieck construction
on the conditional family of Chapter 8. Its nested pullbacks remember the endpoint
and value marks. The two equivalences of types below remove only the terminal
coordinates and the unique arrows of discrete categories. In particular neither
passage to isomorphism classes nor a choice of representatives intervenes.
-/

universe b h v u w m k

noncomputable section

namespace SHIGURE.SolutionFamily.Evaluation

open CategoryTheory CategoryTheory.Pseudofunctor SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- The category of all quadruples (20.2), including comparisons over
input isomorphisms and, if present, changes of coefficients. -/
abbrev Total := Grothendieck A.family

/-- The projection of Construction 20.5 on objects and every comparison. -/
@[simps!]
def projection : A.Total ⥤ U := Grothendieck.forget A.family

/-- Construction 20.5, the literal quadruples with the equality of their
evaluation and specified allowed value parametrize exactly the total objects. -/
def quadruples : A.Total ≃ Σ a : U, Σ c : R.changes.obj ⟨a⟩,
    Σ α : (R.endpoint.app a).obj c ≅ R.input a,
      {e : A.allowed.obj a // A.read a c α = e.val} where
  toFun x := ⟨x.base, x.fiber.fst.fst, x.fiber.fst.iso, x.fiber.snd.as, A.value_eq x.fiber⟩
  invFun x := ⟨x.1, A.atInputObj x.1 x.2.1 x.2.2.1 x.2.2.2.val x.2.2.2.property⟩
  left_inv := by
    rintro ⟨a, ⟨⟨c, ⟨⟨⟩⟩, α⟩, ⟨e⟩, he⟩⟩
    dsimp [atInputObj, endpointFiberObj]
    congr 2
    apply Iso.ext
    apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
  right_inv _ := rfl

/-- Construction 20.5, the endpoint square and the two primitive evaluation
laws force the equation on values, including for a moving rule. -/
theorem value_of_square (x y : A.Total) (τ : x.base ⟶ y.base)
    (γ : (R.changes.map τ.toLoc).toFunctor.obj x.fiber.fst.fst ⟶ y.fiber.fst.fst)
    (square : (R.endpoint.app y.base).map γ ≫ y.fiber.fst.iso.hom =
      (R.carryIso τ x.fiber.fst.fst x.fiber.fst.iso).hom) :
    y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val := by
  have hinv := A.invariant y.base γ
    (R.carryIso τ x.fiber.fst.fst x.fiber.fst.iso) y.fiber.fst.iso square
  exact (A.value_eq y.fiber).symm.trans (hinv.symm.trans
    ((A.natural τ x.fiber.fst.fst x.fiber.fst.iso).trans
      (congrArg (A.values.map τ) (A.value_eq x.fiber))))

/-- Constructor for a comparison of quadruples. Both equations of
Construction 20.5 occur in the two pullback arrows. -/
def compare (x y : A.Total) (τ : x.base ⟶ y.base)
    (γ : (R.changes.map τ.toLoc).toFunctor.obj x.fiber.fst.fst ⟶ y.fiber.fst.fst)
    (square : (R.endpoint.app y.base).map γ ≫ y.fiber.fst.iso.hom =
      (R.carryIso τ x.fiber.fst.fst x.fiber.fst.iso).hom)
    (value : y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val) : x ⟶ y :=
  ⟨τ, ⟨endpointFiberHom (R.endpoint.app y.base) (R.input y.base)
    (x := (R.carry τ).obj x.fiber.fst) (y := y.fiber.fst) γ square,
    Discrete.eqToHom (Subtype.ext value.symm), by
      apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim⟩⟩

/-- Construction 20.5, all and only the pairs with the stated endpoint
and value equations are morphisms. No stabilizer is discarded. -/
def comparisons (x y : A.Total) : (x ⟶ y) ≃ Σ τ : x.base ⟶ y.base,
    {γ : (R.changes.map τ.toLoc).toFunctor.obj x.fiber.fst.fst ⟶ y.fiber.fst.fst //
      (R.endpoint.app y.base).map γ ≫ y.fiber.fst.iso.hom =
        (R.carryIso τ x.fiber.fst.fst x.fiber.fst.iso).hom ∧
      y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val} where
  toFun f := ⟨f.base, f.fiber.fst.fst,
    endpointFiber_hom_condition (R.endpoint.app y.base) (R.input y.base)
      (x := (R.carry f.base).obj x.fiber.fst) (y := y.fiber.fst) f.fiber.fst,
    (congrArg Subtype.val (Discrete.eq_of_hom f.fiber.snd)).symm⟩
  invFun f := A.compare x y f.1 f.2.val f.2.property.1 f.2.property.2
  left_inv := by
    rintro ⟨τ, g⟩
    change Grothendieck.Hom.mk τ _ = Grothendieck.Hom.mk τ g
    congr 1
    apply Limits.CategoricalPullback.hom_ext
    · apply Limits.CategoricalPullback.hom_ext
      · rfl
      · apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
    · apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
  right_inv _ := rfl

/-- The second component of an identity is the given unit comparison
of the admissible rule. -/
theorem id_record (x : A.Total) :
    (𝟙 x : x ⟶ x).fiber.fst.fst =
      (R.changes.mapId ⟨x.base⟩).hom.toNatTrans.app x.fiber.fst.fst := rfl

/-- Composition in (20.2) inserts the rule compositor before applying the
second transport to the first record comparison. -/
theorem comp_record {x y z : A.Total} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).fiber.fst.fst =
      (R.changes.mapComp f.base.toLoc g.base.toLoc).hom.toNatTrans.app x.fiber.fst.fst ≫
      (R.changes.map g.base.toLoc).toFunctor.map f.fiber.fst.fst ≫ g.fiber.fst.fst := rfl

/-- The transported quadruple has record `T τ c`, the endpoint identification
from (20.2a) and the element of V carried by E. -/
theorem push_components (x : A.Total) {b : U} (τ : x.base ⟶ b) :
    (push x τ).fiber.fst.fst = (R.changes.map τ.toLoc).toFunctor.obj x.fiber.fst.fst ∧
    (push x τ).fiber.fst.iso = R.carryIso τ x.fiber.fst.fst x.fiber.fst.iso ∧
    (push x τ).fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val :=
  ⟨rfl, rfl, rfl⟩

/-- Construction 20.5 at fixed coefficients has invertible comparisons
because its input category and every admissible record category are groupoids. -/
theorem total_isGroupoid [IsGroupoid U] : IsGroupoid A.Total :=
  SolutionFamily.total_isGroupoid

/-- The strict fiber has exactly the individual Chapter 8 solutions,
including all the maps over the identity. -/
def strictEquivalence (a : U) : A.family.obj ⟨a⟩ ≌ A.projection.Fiber a :=
  verticalEquivalence A.family a

/-- Construction 20.5 for moving rules, using transport along the given
input isomorphism as the functor from the two-fiber. -/
def twoEquivalence (a : U) : EndpointFiber A.projection a ≌ A.projection.Fiber a :=
  twoFiberEquivalence A.family a

end SHIGURE.SolutionFamily.Evaluation
