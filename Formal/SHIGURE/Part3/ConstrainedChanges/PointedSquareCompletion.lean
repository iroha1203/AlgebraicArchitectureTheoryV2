import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletionEquivalence
import Mathlib.CategoryTheory.Category.Pointed

/-! # The square example and the category of all pointed types

The ordinary singleton-span cocone category is equivalent to `Pointed`.
Passing to cores therefore retains precisely the point-preserving bijections.

## Implementation notes

The ordinary cocone category is first compared with mathlib `Pointed`;
taking cores afterwards retains exactly point-preserving bijections. Taking
cores of the original diagram would incorrectly require its legs to be invertible.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

/-- The square example in an arbitrary ambient category, including all
non-strict fixed identifications and all comparisons. -/
def squareCompletionEquivalence {A : Type u} [Category.{v} A]
    {a b c : A} (f : a ⟶ b) (g : a ⟶ c) :
    Core (PushoutCocone f g) ≌ FixedSquareCompletion f g :=
  coconeCompletionEquivalence (span f g)

/-- The diagram with three singleton vertices and two identity arrows. -/
abbrev singletonSpan : WalkingSpan ⥤ Type u :=
  span (𝟙 (PUnit.{u+1})) (𝟙 (PUnit.{u+1}))

/-- Every leg of the pointed-type square has the specified value. -/
theorem singletonSquareCocone_leg (Z : Type u) (z : Z) (j : WalkingSpan)
    (x : singletonSpan.obj j) : (singletonSquareCocone Z z).ι.app j x = z := by
  cases j with
  | none => rfl
  | some j => cases j <;> rfl

/-- Every leg of a singleton cocone evaluates to its one distinguished point. -/
theorem singletonCocone_leg (c : Cocone singletonSpan.{u})
    (j : WalkingSpan) (x : singletonSpan.obj j) :
    c.ι.app j x = c.ι.app WalkingSpan.zero PUnit.unit := by
  have hleft : c.ι.app WalkingSpan.zero = c.ι.app WalkingSpan.left := by
    simp
  have hright : c.ι.app WalkingSpan.left = c.ι.app WalkingSpan.right := by
    simpa using PushoutCocone.condition
      (f := 𝟙 (PUnit.{u+1})) (g := 𝟙 (PUnit.{u+1})) c
  cases j with
  | none => cases x; rfl
  | some j =>
    cases j with
    | left => cases x; exact (congrFun hleft PUnit.unit).symm
    | right => cases x; exact (congrFun (hleft.trans hright) PUnit.unit).symm

/-- Recover the actual pointed type from every singleton-span cocone. -/
def singletonCoconeToPointed : Cocone singletonSpan.{u} ⥤ Pointed.{u} where
  obj c := ⟨c.pt, c.ι.app WalkingSpan.zero PUnit.unit⟩
  map {c e} f := ⟨f.hom, congrFun (f.w WalkingSpan.zero) PUnit.unit⟩
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- Every pointed type, with every point-preserving map, gives an actual
commutative square whose two fixed edges are singleton identities. -/
def pointedToSingletonCocone : Pointed.{u} ⥤ Cocone singletonSpan.{u} where
  obj Z := singletonSquareCocone Z.X Z.point
  map {Z W} f :=
    { hom := f.toFun
      w j := by
        funext x
        cases j with
        | none => exact f.map_point
        | some j => cases j <;> exact f.map_point }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The ordinary category of singleton-fixed squares recovers all pointed
types and all point-preserving maps, before any isomorphism restriction. -/
def singletonCoconePointedEquivalence : Cocone singletonSpan.{u} ≌ Pointed.{u} :=
  CategoryTheory.Equivalence.mk singletonCoconeToPointed pointedToSingletonCocone
    (NatIso.ofComponents (fun c => Cocones.ext (Iso.refl _) (by
      intro j
      funext x
      change c.ι.app j x =
        (singletonSquareCocone c.pt (c.ι.app WalkingSpan.zero PUnit.unit)).ι.app j x
      rw [singletonSquareCocone_leg]
      exact singletonCocone_leg c j x))
      (by intro c e f; ext; simp [singletonCoconeToPointed, pointedToSingletonCocone]))
    (NatIso.ofComponents (fun Z => Pointed.Iso.mk (Equiv.refl _) rfl)
      (by intro Z W f; rfl))

/-- Example 8.13 recovers every pointed type and every point-preserving
bijection from the whole non-strict fixed-square groupoid. -/
def singletonSquarePointedEquivalence :
    FixedSquareCompletion (𝟙 (PUnit.{u+1})) (𝟙 (PUnit.{u+1})) ≌ Core Pointed.{u} :=
  (coconeCompletionEquivalence singletonSpan).symm.trans
    singletonCoconePointedEquivalence.core

/-- The comparison maps in `Core Pointed` are exactly point-preserving
set bijections, with no cardinality restriction on the pointed types. -/
def pointedCoreHomEquiv (X Y : Pointed.{u}) :
    ((Core.mk X) ⟶ (Core.mk Y)) ≃ {e : X ≃ Y // e X.point = Y.point} where
  toFun β := ⟨((forget Pointed).mapIso β.iso).toEquiv, β.iso.hom.map_point⟩
  invFun e := CoreHom.mk (Pointed.Iso.mk e.val e.property)
  left_inv β := by
    apply Core.hom_ext
    apply Pointed.Hom.ext
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl

/-- The positive concrete square has exactly its specified apex type. -/
theorem singletonSquareCompletion_apex (Z : Type u) (z : Z) :
    (singletonSquareCompletion Z z).fst.of.obj WithTerminal.star = Z := rfl

/-- The groupoid equivalence reads the concrete square as its original set. -/
theorem singletonSquarePointedEquivalence_type (Z : Type u) (z : Z) :
    ((singletonSquarePointedEquivalence.functor.obj
      (singletonSquareCompletion Z z)).of).X = Z := rfl

/-- The groupoid equivalence reads the concrete square as its original point. -/
theorem singletonSquarePointedEquivalence_point (Z : Type u) (z : Z) :
    ((singletonSquarePointedEquivalence.functor.obj
      (singletonSquareCompletion Z z)).of).point = z := rfl

end SHIGURE.ConstrainedChanges
