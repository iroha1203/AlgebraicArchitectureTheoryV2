import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-!
# Lifts with a specified reduction isomorphism (Setting 12.1)

Implementation notes. Use the groupoid fiber of Construction 8.8 on the
coefficient functor. The discrete equality fiber has no nonidentity
automorphisms. Replacing the groupoid by that fiber would discard all
basis changes inducing the identity on the specified reduction.
-/

noncomputable section
namespace SHIGURE.Unmarked
open CategoryTheory Limits ConstrainedChanges
universe u v w t
variable {C : Type u} {M : Type w} [Groupoid.{v} C] [Groupoid.{t} M] (F : C ⥤ M) (D : M)

/-- Objects over the original data with a chosen reduction isomorphism.
The maps are precisely the comparisons respecting that isomorphism. -/
abbrev Lifts := EndpointFiber F D

/-- The set of lifts with literal reduction in fixed coordinates. -/
abbrev Strict := {X : C // F.obj X = D}

/-- Forgetting fixed coordinates keeps the canonical reduction isomorphism. -/
def forget : Discrete (Strict F D) ⥤ Lifts F D :=
  Discrete.functor fun x => endpointFiberObj F D x.val (eqToIso x.property)

/-- The arrows in Setting 12.1, with their exact compatibility condition. -/
def arrows (x y : Lifts F D) :
    (x ⟶ y) ≃ {f : x.fst ⟶ y.fst // F.map f ≫ y.iso.hom = x.iso.hom} where
  toFun f := ⟨f.fst, endpointFiber_hom_condition F D f⟩
  invFun f := endpointFiberHom F D f.val f.property
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- A nontrivial change of basis over the identity witnesses that passing
from the set of marked lifts to the groupoid loses fullness. -/
theorem not_full (x : Strict F D) (f : x.val ⟶ x.val) (hf : F.map f = 𝟙 _)
    (hne : f ≠ 𝟙 _) : ¬ (forget F D).Full := by
  intro h
  let X := Discrete.mk x
  let Y := (forget F D).obj X
  let g : Y ⟶ Y := endpointFiberHom F D f (by rw [hf]; exact Category.id_comp _)
  obtain ⟨p, hp⟩ := (forget F D).map_surjective g
  rw [Subsingleton.elim p (𝟙 X), CategoryTheory.Functor.map_id] at hp
  exact hne (congrArg (fun a : Y ⟶ Y => a.fst) hp.symm)

/-- All objects in Setting 12.1, with no equality restriction or quotient
on the choice of identification with the original realization. -/
def objects : Lifts F D ≃ Σ X : C, F.obj X ≅ D where
  toFun x := ⟨x.fst, x.iso⟩
  invFun x := endpointFiberObj F D x.1 x.2
  left_inv x := by
    obtain ⟨c, ⟨⟨⟩⟩, i⟩ := x
    rfl
  right_inv _ := rfl

/-- The specified identification is recovered along with the lifted realization. -/
theorem objects_apply (x : Lifts F D) : objects F D x = ⟨x.fst, x.iso⟩ := rfl

end SHIGURE.Unmarked
