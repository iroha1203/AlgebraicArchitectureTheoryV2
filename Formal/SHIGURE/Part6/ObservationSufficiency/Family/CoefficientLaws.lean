import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Coefficients
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Moving

/-! # Coherence of the all-solution projection over coefficients

## Implementation notes

For Construction 20.5 we verify the two triangles and the pentagon by
cancellation over the corresponding input diagram. On the joint category
each side is a factorization of the same composite of coefficient lifts.
This gives a mathlib pseudofunctor with the originally specified comparison
components, including when the input unitor or compositor is nontrivial.
-/

universe b h d e v u w m k

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor SHIGURE.ConstrainedChanges

variable {B : Type b} [Category.{h} B]
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{e,d})

section Coherence

variable (F : Pseudofunctor (LocallyDiscrete (Grothendieck G)) Cat.{v,u})
  [∀ x : Grothendieck G, IsGroupoid (F.obj ⟨x⟩)]

/-- Equality of coefficient arrows gives the unique comparison over the
input equality carrying one joint lift to the other. This form handles
the associativity and unit identifications in the coefficient category. -/
private theorem through_ext {a b : B} {f g : a ⟶ b} (e : f = g)
    (x : AtCoefficient G F a)
    (m : (rebase G F f).obj x ⟶ (rebase G F g).obj x)
    (h : m.base = (G.map₂ (eqToHom (congrArg (fun s : a ⟶ b => s.toLoc) e))).toNatTrans.app
      x.base)
    (w : through G F f x ≫ (joint G F b).map m = through G F g x) :
    m = ((eqToHom (congrArg (fun s : a ⟶ b => (rebase G F s).toCatHom) e)).toNatTrans.app x) := by
  subst g
  apply cancel_along F (atInput G b) (through G F f x)
  · simpa using h
  · rw [w]
    simp

/-- The inverse compositor recovers the direct coefficient lift from two
successive lifts. This is the backward half of the pentagon calculation. -/
private theorem through_comp_inv {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : AtCoefficient G F a) :
    through G F f x ≫ through G F g ((rebase G F f).obj x) ≫
        (joint G F c).map ((rebaseComp G F f g).inv.app x) =
      through G F (f ≫ g) x := by
  rw [← Category.assoc, ← through_comp, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]

/-- The inverse comparator is sent to the inverse input comparator by the
projection functor, as needed on the returning side of the pentagon. -/
private theorem rebaseComp_inv_base {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : AtCoefficient G F a) :
    ((rebaseComp G F f g).inv.app x).base =
      (G.mapComp f.toLoc g.toLoc).inv.toNatTrans.app x.base := by
  let P := Grothendieck.forget (along F (atInput G c))
  apply (cancel_epi ((Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom.app x.base)).mp
  calc
    _ = P.map ((rebaseComp G F f g).hom.app x ≫ (rebaseComp G F f g).inv.app x) :=
      (P.map_comp _ _).symm
    _ = 𝟙 _ := by rw [Iso.hom_inv_id_app, Functor.map_id]
    _ = _ := ((Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc)).hom_inv_id_app x.base).symm

/-- Construction 20.5, all solutions at every coefficient, with the two
unit laws and the pentagon for changes of coefficients on the entire category. -/
def coefficientFamily :
    Pseudofunctor (LocallyDiscrete B) Cat.{max e v, max d u} :=
  LocallyDiscrete.mkPseudofunctor (fun a => Cat.of (AtCoefficient G F a))
    (fun f => (rebase G F f).toCatHom)
    (fun a => Cat.Hom.isoMk (rebaseUnit G F a))
    (fun f g => Cat.Hom.isoMk (rebaseComp G F f g))
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply through_ext G F (Category.assoc f g h) x
      · dsimp
        rw [rebaseComp_inv_base, rebaseComp_inv_base]
        exact congrArg (fun t => t.toNatTrans.app x.base)
          (G.map₂_associator f.toLoc g.toLoc h.toLoc).symm
      · dsimp
        simp only [Functor.map_comp, Category.id_comp]
        rw [← Category.assoc (through G F ((f ≫ g) ≫ h) x), through_comp,
          Category.assoc (through G F (f ≫ g) x), ← Category.assoc (through G F h _),
          through_naturality, Category.assoc ((joint G F c).map _),
          ← Category.assoc (through G F (f ≫ g) x), through_comp, Category.assoc (through G F f x),
          ← Category.assoc (through G F h _), ← Category.assoc (through G F g _),
          through_comp_inv, through_comp_inv])
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply through_ext G F (Category.id_comp f) x
      · exact congrArg (fun t => t.toNatTrans.app x.base)
          (G.map₂_left_unitor f.toLoc).symm
      · dsimp
        simp only [Functor.map_comp, Category.comp_id]
        rw [← Category.assoc, through_comp, Category.assoc, through_naturality,
          ← Category.assoc, through_unit, Category.id_comp])
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply through_ext G F (Category.comp_id f) x
      · exact congrArg (fun t => t.toNatTrans.app x.base)
          (G.map₂_right_unitor f.toLoc).symm
      · dsimp
        simp only [Functor.map_comp, Category.comp_id]
        rw [← Category.assoc, through_comp, Category.assoc, through_unit, Category.comp_id])

/-- The projection of Construction 20.5 is strongly natural with respect to
coefficient change. Its unit and composite comparisons read back the original
input comparators. -/
def coefficientProjection : FamilyComparison (coefficientFamily G F) G where
  app a := Grothendieck.forget (along F (atInput G a))
  naturality _ := Iso.refl _
  unit _ _ := Category.id_comp _
  composition _ _ _ := by
    dsimp
    simp
    rfl

end Coherence

namespace Evaluation

variable {R : Records.{max b d,max h e,v,u,w,m} (Grothendieck G)}
  (A : Evaluation.{max b d,max h e,v,u,w,m,k} R)

/-- The coefficient pseudofunctor in Construction 20.5 and its projection,
constructed from the primitive data of (20.2a) on the joint input category. -/
def overCoefficients : FamilyComparison (coefficientFamily G A.family) G :=
  coefficientProjection G A.family

/-- On the quadruple of a solution the coefficient functor keeps precisely
the specified record, identification and transported value and acts on the
input by the given input functor. -/
theorem coefficient_components {a b : B} (f : a ⟶ b) (x : AtCoefficient G A.family a) :
    let τ := (inputChange G f).app x.base
    let y := (rebase G A.family f).obj x
    y.base = (G.map f.toLoc).toFunctor.obj x.base ∧
    y.fiber.fst.fst = (R.changes.map τ.toLoc).toFunctor.obj x.fiber.fst.fst ∧
    y.fiber.fst.iso = R.carryIso τ x.fiber.fst.fst x.fiber.fst.iso ∧
    y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val :=
  ⟨rfl, A.push_components ((joint G A.family a).obj x) ((inputChange G f).app x.base)⟩

/-- At a fixed coefficient the strict fiber of the strongly natural
projection is the original conditional category at exactly that input. -/
def strictAtCoefficient (a : B) (i : G.obj ⟨a⟩) :
    A.family.obj ⟨⟨a, i⟩⟩ ≌ ((A.overCoefficients G).app a).Fiber i :=
  verticalEquivalence (along A.family (atInput G a)) i

/-- The strict-fiber comparison is still bijective on objects after
taking the coefficient-wise solution category. -/
theorem strictAtCoefficient_bijective (a : B) (i : G.obj ⟨a⟩) :
    Function.Bijective (A.strictAtCoefficient G a i).functor.obj :=
  (verticalObjects (along A.family (atInput G a)) i).bijective

/-- Construction 20.5, the two-fiber comparison for the projection at
one coefficient. It uses only the input mark for its inverse transport. -/
def twoAtCoefficient (a : B) (i : G.obj ⟨a⟩) :
    EndpointFiber ((A.overCoefficients G).app a) i ≌ ((A.overCoefficients G).app a).Fiber i :=
  letI : ∀ j : G.obj ⟨a⟩, IsGroupoid ((along A.family (atInput G a)).obj ⟨j⟩) :=
    fun j => A.fiberIsGroupoid ⟨a, j⟩
  twoFiberEquivalence (along A.family (atInput G a)) i

end Evaluation

end SHIGURE.SolutionFamily
