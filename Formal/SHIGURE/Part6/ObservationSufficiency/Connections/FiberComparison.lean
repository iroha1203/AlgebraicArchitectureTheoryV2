import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # An equivalence over the inputs compares choices with their marks

Section 20.5, after Problem 20.12. We retain the identification with a
fixed input when transporting a solution along a comparison.

## Implementation notes

The marked fiber of Construction 8.8 is a categorical pullback. The
comparison uses its existing transport functor. We allow general categories
so the same argument applies to the categories of diagrams of solutions
over noninvertible coefficient maps. The base functor stays the identity.
-/

universe c c' u j d d' v k

noncomputable section

namespace SHIGURE.SolutionFamily.Sections

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {C : Type c} [Category.{d} C] {C' : Type c'} [Category.{d'} C']
  {U : Type u} [Category.{v} U] {J : Type j} [Category.{k} J]
  {p : C ⥤ U} {p' : C' ⥤ U} (L : C ⥤ C') (e : L ⋙ p' ≅ p)

/-- Change the family over a fixed input, retaining the identification. -/
def compareFiber (a : U) : EndpointFiber p a ⥤ EndpointFiber p' a :=
  pullbackMap L (𝟭 U) (𝟭 _) (e ≪≫ (Functor.rightUnitor p).symm) (Iso.refl _)

/-- The underlying object is carried by the given comparison. -/
theorem compareFiber_fst (a : U) (x : EndpointFiber p a) :
    ((compareFiber L e a).obj x).fst = L.obj x.fst := rfl

/-- The identification is transported by the comparison over inputs. -/
theorem compareFiber_iso (a : U) (x : EndpointFiber p a) :
    ((compareFiber L e a).obj x).iso.hom = e.hom.app x.fst ≫ x.iso.hom := by
  simp [compareFiber, pullbackMap]

/-- A morphism of marked objects retains its underlying comparison. -/
theorem compareFiber_map (a : U) {x y : EndpointFiber p a} (f : x ⟶ y) :
    ((compareFiber L e a).map f).fst = L.map f.fst := rfl

/-- The inverse image of an arrow preserves the original mark, even when
the mark has nontrivial automorphisms. -/
theorem preimage_condition [L.Full] (a : U) {x y : EndpointFiber p a}
    (f : (compareFiber L e a).obj x ⟶ (compareFiber L e a).obj y) :
    p.map (L.preimage f.fst) ≫ y.iso.hom = x.iso.hom := by
  have h := endpointFiber_hom_condition p' a f
  rw [compareFiber_iso, compareFiber_iso] at h
  have n := e.hom.naturality (L.preimage f.fst)
  dsimp only [Functor.comp_map] at n
  rw [L.map_preimage] at n
  rw [← cancel_epi (e.hom.app x.fst), ← Category.assoc, ← n, Category.assoc, h]

/-- An equivalence of the total families over their input category gives
an equivalence on every marked fiber. -/
theorem compareFiber_equivalence [L.IsEquivalence] (a : U) :
    (compareFiber L e a).IsEquivalence where
  faithful := ⟨fun {x y} {f g} h => by
    apply CategoricalPullback.hom_ext _ (Subsingleton.elim _ _)
    apply L.map_injective
    exact congrArg (fun t : (compareFiber L e a).obj x ⟶ (compareFiber L e a).obj y => t.fst) h⟩
  full := ⟨fun {x y} f =>
    ⟨endpointFiberHom p a (L.preimage f.fst) (preimage_condition L e a f),
      CategoricalPullback.hom_ext (L.map_preimage _) (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun y => by
    let i := L.objObjPreimageIso y.fst
    refine ⟨⟨L.objPreimage y.fst, y.snd, (e.app _).symm ≪≫ p'.mapIso i ≪≫ y.iso⟩,
      ⟨CategoricalPullback.mkIso i (Iso.refl _) ?_⟩⟩
    rw [compareFiber_iso]
    simp⟩

end SHIGURE.SolutionFamily.Sections
