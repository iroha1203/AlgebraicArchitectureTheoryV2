import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConstraints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGaugeComp
import Mathlib.CategoryTheory.Groupoid.Basic

/-! # All affine lifts and the actual squares between them (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

open CategoryTheory
namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)

/-- Actual affine comparisons are determined on every input at every vertex. -/
theorem arrow_ext {g h : S.Actual L E} {b d : S.Arrow L E g h}
    (e : ∀ i x, (b.val i).val x = (d.val i).val x) : b = d :=
  Subtype.ext (funext fun i => Subtype.ext (AffineEquiv.ext (e i)))

variable {f g h l : S.Actual L E}

/-- The identity arrow uses the identity comparison at every vertex. -/
def identity (f : S.Actual L E) : S.Arrow L E f f :=
  ⟨P.gaugeId π,fun _ _ _ => rfl,P.intertwines_id π _⟩

/-- Compose affine comparisons in the order of travel. -/
def compose (b : S.Arrow L E f g) (d : S.Arrow L E g h) : S.Arrow L E f h :=
  ⟨P.gaugeComp π b.val d.val,fun i hi x => by
    change (d.val i).val ((b.val i).val x) = x
    rw [b.property.1 i hi,d.property.1 i hi],
    P.intertwines_comp π b.property.2 d.property.2⟩

/-- Invert each vertex comparison. -/
def reverse (b : S.Arrow L E f g) : S.Arrow L E g f :=
  ⟨P.gaugeInv π b.val,fun i hi x => by
    change (b.val i).val.symm x = x
    apply (b.val i).val.injective
    rw [AffineEquiv.apply_symm_apply,b.property.1 i hi],
    P.intertwines_inv π b.property.2⟩

/-- Associativity follows on all inputs of the underlying affine maps. -/
theorem compose_assoc (b : S.Arrow L E f g) (d : S.Arrow L E g h)
    (r : S.Arrow L E h l) :
    S.compose L E (S.compose L E b d) r = S.compose L E b (S.compose L E d r) :=
  S.arrow_ext L E fun _ _ => rfl

/-- Composition is the composition of the actual vertex automorphisms.
No freeness is used in defining the category. -/
instance actualGroupoid : Groupoid (S.Actual L E) where
  Hom := S.Arrow L E
  id := S.identity L E
  comp := S.compose L E
  id_comp _ := S.arrow_ext L E fun _ _ => rfl
  comp_id _ := S.arrow_ext L E fun _ _ => rfl
  assoc := S.compose_assoc L E
  inv := S.reverse L E
  inv_comp b := S.arrow_ext L E fun i x => (b.val i).val.apply_symm_apply x
  comp_inv b := S.arrow_ext L E fun i x => (b.val i).val.symm_apply_apply x

end Source
end Core

end SHIGURE.AffineReduction
