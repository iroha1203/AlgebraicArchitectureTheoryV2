import Formal.SHIGURE.Part4.DoubleDescent.CopyReadRestriction
import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentComponent

/-! # The pointwise arrow on a common declaration context

## Implementation notes

Chapter 3 uses singleton extensions on omitted sorts. The casts at retained
sorts must cancel with those of the two comparison maps. Using the original
local carriers makes the result independent of the chosen common context.
-/

noncomputable section
namespace SHIGURE.CopyRead
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}
variable {W : DeclarationContext P} {A : Models U} {B : Models V} {a : W ≤ U} {b : W ≤ V}

/-- Read an arbitrary overlap arrow between the two named reducts. -/
def between (x : S) (m : restrictDeclarations (namesOfLE a) (copied S A) ⟶
    restrictDeclarations (namesOfLE b) (copied S B)) : A.restrict a ⟶ B.restrict b :=
  atPoint x ((restriction S a A).hom ≫ m ≫ (restriction S b B).inv)

/-- On each common sort both casts cancel, leaving the original table. -/
theorem between_component (x : S) (m : restrictDeclarations (namesOfLE a) (copied S A) ⟶
    restrictDeclarations (namesOfLE b) (copied S B)) (s : SortName W)
    (z : A.obj.carrier s.val) :
    Inclusion.Native.component (a := a) (b := b) (A := A) (B := B)
      (between x m) s.val s.property z = ConstSplit.read (m.onSort s) x z := by
  let c := (restriction S a A).hom.onSort s
  let d := (restriction S b B).inv.onSort s
  have e := atPoint_onSort x ((restriction S a A).hom ≫ m ≫ (restriction S b B).inv) s
  change _ = ConstSplit.read (c ≫ m.onSort s ≫ d) x at e
  dsimp only [c, d] at e
  rw [ConstSplit.read_comp, ConstSplit.read_comp, restriction_hom, restriction_inv,
    ConstSplit.read_constant, ConstSplit.read_constant] at e
  unfold Inclusion.Native.component between
  rw [e]
  simp only [Function.comp_apply, cast_cast, cast_eq]

/-- Copy the native overlap map, removing the singleton-extension casts. -/
def onOverlap (S : Scheme.{u}) (f : A.restrict a ⟶ B.restrict b) :
    restrictDeclarations (namesOfLE a) (copied S A) ⟶
      restrictDeclarations (namesOfLE b) (copied S B) :=
  (restriction S a A).inv ≫ lift S f ≫ (restriction S b B).hom

/-- The copied overlap arrow acts by its native component on all tests. -/
theorem onOverlap_onSort (S : Scheme.{u}) (f : A.restrict a ⟶ B.restrict b)
    (s : SortName W) :
    (onOverlap (a := a) (b := b) (A := A) (B := B) S f).onSort s =
      constantCarrierMap S (Inclusion.Native.component (a := a) (b := b)
        (A := A) (B := B) f s.val s.property) := by
  change (restriction S a A).inv.onSort s ≫ (lift S f).onSort s ≫
    (restriction S b B).hom.onSort s = _
  rw [restriction_inv, lift_onSort, restriction_hom]
  ext T x
  rfl

end SHIGURE.CopyRead
