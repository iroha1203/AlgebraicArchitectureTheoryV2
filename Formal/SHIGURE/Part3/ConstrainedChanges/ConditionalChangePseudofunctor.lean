import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullbackPseudofunctor
import Mathlib.CategoryTheory.Subfunctor.Basic

/-! # The entire conditional change family

Construction 8.8 and Corollary 8.9, including coefficient/context
pseudofunctor coherence. The evaluation condition is mathlib's genuine
`Subfunctor` of a type-valued functor, rather than an arbitrary map of
values. Consequently its fiber witness is unique.
-/

universe u b h v₁ u₁ v₂ u₂

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

variable {B : Type b} [Category.{h} B]

/-- Morphisms between any two specified discrete values are unique. -/
private theorem discreteValueHomUnique {α : Type u} {x y : Discrete α}
    (f g : x ⟶ y) : f = g :=
  Subsingleton.elim f g

/-- A set-valued coefficient/context functor is read as discrete
groupoids, with the original maps on all its values. -/
def discreteValueFamily (E : B ⥤ Type u) : Pseudofunctor (LocallyDiscrete B) Cat.{u,u} :=
  LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (Discrete (E.obj b)))
    (fun f => Functor.toCatHom (Discrete.functor (fun x => Discrete.mk (E.map f x))))
    (fun b => Cat.Hom.isoMk (Discrete.natIso (fun x => eqToIso (by
      apply Discrete.ext
      change E.map (𝟙 b) x.as = x.as
      rw [E.map_id]
      rfl))))
    (fun f g => Cat.Hom.isoMk (Discrete.natIso (fun x => eqToIso (by
      apply Discrete.ext
      change E.map (f ≫ g) x.as = E.map g (E.map f x.as)
      rw [E.map_comp]
      rfl))))
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply discreteValueHomUnique (α := E.obj d))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply discreteValueHomUnique (α := E.obj b))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply discreteValueHomUnique (α := E.obj b))

/-- A natural map of set-valued functors gives the actual strongly
natural map of their discrete groupoid families. -/
def discreteValueTransformation {E E' : B ⥤ Type u} (q : E ⟶ E') :
    Pseudofunctor.StrongTrans (discreteValueFamily E) (discreteValueFamily E') where
  app b := Functor.toCatHom (Discrete.functor (fun x => Discrete.mk (q.app b.as x)))
  naturality f := Cat.Hom.isoMk (Discrete.natIso (fun x => eqToIso (by
    apply Discrete.ext
    exact congrArg (fun k => k x.as) (q.naturality f.as))))
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply discreteValueHomUnique (α := E'.obj b.as)
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply discreteValueHomUnique (α := E'.obj a.as)
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply discreteValueHomUnique (α := E'.obj c.as)

/-- The one-point groupoid family used to select a fixed realization
over every coefficient/context fiber. -/
def terminalGroupoidFamily : Pseudofunctor (LocallyDiscrete B) Cat.{0,0} :=
  discreteValueFamily ((Functor.const B).obj PUnit.{1})

variable (Changes : Pseudofunctor (LocallyDiscrete B) Cat.{v₁,u₁})
  (Models : Pseudofunctor (LocallyDiscrete B) Cat.{v₂,u₂})
  (endpoint : FamilyComparison Changes Models)
  (fixed : FamilyComparison (terminalGroupoidFamily (B := B)) Models)

/-- The first two-fiber product in Construction 8.8, retaining the
specified endpoint identification over every base object. -/
def endpointChangeFamily : Pseudofunctor (LocallyDiscrete B) Cat.{v₁,max u₁ v₂} :=
  twoPullbackFamily Changes (terminalGroupoidFamily (B := B)) Models endpoint fixed

/-- Equation (8.1) as a complete pseudofunctor. The endpoint
identification is an input to `evaluation`, which is comparison-invariant
because its target is discrete. -/
def conditionalChangeFamily (E : B ⥤ Type u) (V : Subfunctor E)
    (evaluation : FamilyComparison
      (endpointChangeFamily Changes Models endpoint fixed) (discreteValueFamily E)) :
    Pseudofunctor (LocallyDiscrete B) Cat.{max v₁ u, max u₁ v₂ u} :=
  twoPullbackFamily (endpointChangeFamily Changes Models endpoint fixed)
    (discreteValueFamily V.toFunctor) (discreteValueFamily E)
    evaluation (FamilyComparison.ofStrong (discreteValueTransformation V.ι))

/-- The fiberwise object condition of Equation (8.1) retains the actual
independent change, its fixed identification and the unique subset value. -/
theorem conditionalChangeFamily_value_unique (E : B ⥤ Type u) (V : Subfunctor E)
    (evaluation : FamilyComparison
      (endpointChangeFamily Changes Models endpoint fixed) (discreteValueFamily E))
    (b : B)
    (x y : (conditionalChangeFamily Changes Models endpoint fixed E V evaluation).obj ⟨b⟩)
    (h : x.fst = y.fst) : x.snd.as = y.snd.as := by
  apply Subtype.ext
  have hx := Discrete.eq_of_hom x.iso.hom
  have hy := Discrete.eq_of_hom y.iso.hom
  change ((evaluation.app b).obj x.fst).as = x.snd.as.val at hx
  change ((evaluation.app b).obj y.fst).as = y.snd.as.val at hy
  exact hx.symm.trans ((congrArg (fun z => ((evaluation.app b).obj z).as) h).trans hy)

/-- Coefficient/context transport of the full conditional family
preserves its original subset witness, through the specified subfunctor
map, without replacing the condition by a general lifting problem. -/
theorem conditionalChangeFamily_value_transport (E : B ⥤ Type u) (V : Subfunctor E)
    (evaluation : FamilyComparison
      (endpointChangeFamily Changes Models endpoint fixed) (discreteValueFamily E))
    {a b : B} (f : a ⟶ b)
    (x : (conditionalChangeFamily Changes Models endpoint fixed E V evaluation).obj ⟨a⟩) :
    (((conditionalChangeFamily Changes Models endpoint fixed E V evaluation).map f.toLoc).toFunctor.obj x).snd.as.val =
      E.map f x.snd.as.val := rfl

end

end SHIGURE.ConstrainedChanges
