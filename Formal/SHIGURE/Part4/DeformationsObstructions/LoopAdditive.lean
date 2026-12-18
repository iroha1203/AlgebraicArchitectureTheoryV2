import Formal.SHIGURE.Part4.DeformationsObstructions.LoopBand
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFamily
import Formal.SHIGURE.Part4.DeformationsObstructions.BandGlobal

/-! # Corrections in Propositions 12.7 and 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U} (L : Band D M) (g : Transitions D)
  {A B : Region U} {i j k l : I}

/-- Every possible correction of ordered pairs corresponds to a unique
one-cochain on the very same cover. -/
def additive : Cochains M 1 ≃ Family D where
  toFun a s := identify L (overlap_le U s 0) (Multiplicative.ofAdd (a s))
  invFun f s := ((identify L (overlap_le U s 0)).symm (f s)).toAdd
  left_inv a := funext fun s => congrArg Multiplicative.toAdd
    ((identify L (overlap_le U s 0)).symm_apply_apply (Multiplicative.ofAdd (a s)))
  right_inv f := funext fun s => (identify L (overlap_le U s 0)).apply_symm_apply (f s)

/-- The two prescriptions produce the same transition on every full pair. -/
theorem correct_additive (a : Cochains M 1) :
    correct g (additive L a) = g.adjust L a := rfl

/-- Read a loop as the composite along its three oriented edges. -/
theorem around_hom (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k) :
    (around g hi hj hk).hom = inv (g.entry hi hk) ≫ g.entry hj hk ≫ g.entry hi hj :=
  defect_hom _ _ _

/-- The loop is the automorphism corresponding to the Čech discrepancy. -/
theorem discrepancy (s : Simplex I 2) :
    around g (overlap_le U s 0) (overlap_le U s 1) (overlap_le U s 2) =
      identify L (overlap_le U s 0) (Multiplicative.ofAdd (g.discrepancy L s)) := by
  apply Aut.ext
  rw [around_hom,identify_hom,
    g.entry_of_lt _ _ (s.strictMono (by decide)),
    g.entry_of_lt _ _ (s.strictMono (by decide)),
    g.entry_of_lt _ _ (s.strictMono (by decide))]
  exact (L.ratio_apply _ _).symm

end SHIGURE.Banded.Loop
