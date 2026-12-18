import Formal.SHIGURE.Part4.DeformationsObstructions.LoopTriangle

/-! # The abelian identifications in Proposition 12.18

## Implementation notes

The band identifies sections with endomorphisms under composition.
The group Aut multiplies in reverse composition order, so the
multiplicative equivalence uses commutativity of the coefficients.
Conjugation must preserve sections even over smaller intersections.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U} (L : Band D M) (g : Transitions D)
  {A B : Region U} {i j k l : I}

/-- Identify the abelian coefficient group with the entire
automorphism group at one of the chosen local objects. -/
def identify (hi : A ≤ piece U i) :
    Multiplicative (sections M A) ≃* Aut (D.obj (here i hi)) where
  toFun a := asIso (L.iota hi a.toAdd)
  invFun f := Multiplicative.ofAdd ((L.iota hi).symm f.hom)
  left_inv a := congrArg Multiplicative.ofAdd ((L.iota hi).symm_apply_apply a.toAdd)
  right_inv f := Aut.ext ((L.iota hi).apply_symm_apply f.hom)
  map_mul' a b := by
    apply Aut.ext
    change L.iota hi (a.toAdd + b.toAdd) = L.iota hi b.toAdd ≫ L.iota hi a.toAdd
    rw [add_comm,L.add]

omit [LinearOrder I] in
/-- The underlying map is the given identification. -/
theorem identify_hom (hi : A ≤ piece U i) (a : sections M A) :
    (identify L hi (Multiplicative.ofAdd a)).hom = L.iota hi a := rfl

/-- Conjugation carries the same section across a compatible transition. -/
theorem unchanged (hg : Aligned L g) (hi : A ≤ piece U i) (hj : A ≤ piece U j)
    (e : i < j) (a : sections M A) :
    transport (g.entry hi hj) (identify L hj (Multiplicative.ofAdd a)) =
      identify L hi (Multiplicative.ofAdd a) := by
  apply Aut.ext
  rw [transport_hom,identify_hom,identify_hom,g.entry_of_lt hi hj e,
    Band.Central.apply (hg.link hi hj e), IsIso.inv_hom_id_assoc]

end SHIGURE.Banded.Loop
