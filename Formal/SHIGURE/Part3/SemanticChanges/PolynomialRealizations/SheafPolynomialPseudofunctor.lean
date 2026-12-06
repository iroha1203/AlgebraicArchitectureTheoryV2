import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPullbackCoherence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # The pseudofunctor of independent polynomial sheaf models

The identity, two-stage composition and three-stage coherence are the native
module pullback constraints at every original sort. Faithfulness of the
carrier readout reduces the triangle and pentagon equations to the already
proved scheme-module pseudofunctor equations.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite

variable (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (n : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)

/-- Original polynomial models and all primitive-preserving linear arrows form a scheme pseudofunctor. -/
def sheafPolynomialModelsPseudofunctor :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (SheafPolynomialModel X.unop T n d))
    (fun f => (sheafPolynomialModelPullback (T := T) (n := n) (d := d) f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (sheafPolynomialModelPullbackId (T := T) (n := n) (d := d) X.unop))
    (fun f g => Cat.Hom.isoMk (sheafPolynomialModelPullbackComp (T := T) (n := n) (d := d)
      f.unop g.unop).symm)
    ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.eqToHom_app]
    apply SheafPolynomialHom.ext
    funext s
    have coherence := congrArg (fun η => η.app (A.str.carrier s))
      (Scheme.Modules.pseudofunctor_associativity h.unop g.unop f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, eqToHom_app, sheafPolynomial_comp_onSort,
      SheafPolynomialHom.pullback_onSort, sheafPolynomialModelPullbackComp_hom_onSort,
      sheafPolynomialModelPullbackComp_inv_onSort, sheafPolynomial_id_onSort,
      sheafPolynomial_eqToHom_onSort] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.eqToHom_app]
    apply SheafPolynomialHom.ext
    funext s
    have coherence := congrArg (fun η => η.app (A.str.carrier s))
      (Scheme.Modules.pseudofunctor_left_unitality f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      eqToHom_app, sheafPolynomial_comp_onSort, SheafPolynomialHom.pullback_onSort,
      sheafPolynomialModelPullbackComp_inv_onSort, sheafPolynomialModelPullbackId_hom_onSort,
      sheafPolynomial_id_onSort, sheafPolynomial_eqToHom_onSort] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.eqToHom_app]
    apply SheafPolynomialHom.ext
    funext s
    have coherence := congrArg (fun η => η.app (A.str.carrier s))
      (Scheme.Modules.pseudofunctor_right_unitality f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app, sheafPolynomial_comp_onSort, SheafPolynomialHom.pullback_onSort,
      sheafPolynomialModelPullbackComp_inv_onSort, sheafPolynomialModelPullbackId_hom_onSort,
      sheafPolynomial_id_onSort, sheafPolynomial_eqToHom_onSort] using coherence

/-- The original pseudofunctor fiber is the actual fixed-rank polynomial model category. -/
@[simp] theorem sheafPolynomialModelsPseudofunctor_obj (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (sheafPolynomialModelsPseudofunctor T n d).obj X =
      Cat.of (SheafPolynomialModel X.as.unop T n d) := rfl

/-- The original pseudofunctor arrow evaluates to the actual pulled model on every object. -/
@[simp] theorem sheafPolynomialModelsPseudofunctor_map_obj {X Y : Scheme.{u}}
    (f : Y ⟶ X) (A : SheafPolynomialModel X T n d) :
    ((sheafPolynomialModelsPseudofunctor T n d).map f.op.toLoc).toFunctor.obj A = A.pullback f := rfl

/-- The original pseudofunctor arrow retains every actual pulled module map and primitive equation. -/
@[simp] theorem sheafPolynomialModelsPseudofunctor_map_map {X Y : Scheme.{u}}
    (f : Y ⟶ X) {A B : SheafPolynomialModel X T n d} (H : A ⟶ B) :
    ((sheafPolynomialModelsPseudofunctor T n d).map f.op.toLoc).toFunctor.map H = H.pullback f := rfl

end SHIGURE.PolynomialRealizations
