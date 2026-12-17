import Formal.SHIGURE.Part4.DeformationsObstructions.BandRatio
import Mathlib.Tactic.Abel

/-! # Correcting arrows by target automorphisms -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

namespace Band
variable (L : Band D M) {A : Region U} {i j k : I}
variable {hi : A ≤ piece U i} {hj : A ≤ piece U j} {hk : A ≤ piece U k}

/-- Postcomposing with an automorphism preserves the conjugation condition. -/
theorem Central.shift {L : Band D M} {f : D.obj (here j hj) ⟶ D.obj (here i hi)}
    (hf : L.Central f) (x : sections M A) : L.Central (f ≫ L.iota hi x) := by
  intro B h a
  rw [D.cut_comp,L.natural,← Category.assoc,hf h a,Category.assoc,Category.assoc,
    ← L.add,← L.add,add_comm a]

/-- All changes take place at the same three objects. The two short
arrows add their corrections, and the direct arrow subtracts its own. -/
theorem triangle_shift (f : D.obj (here k hk) ⟶ D.obj (here j hj))
    (g : D.obj (here j hj) ⟶ D.obj (here i hi)) (p : D.obj (here k hk) ⟶ D.obj (here i hi))
    (hg : L.Central g) (a b c : sections M A) :
    L.ratio ((f ≫ L.iota hj a) ≫ (g ≫ L.iota hi c)) (p ≫ L.iota hi b) =
      L.ratio (f ≫ g) p + (a - b + c) := by
  rw [L.ratio_eq,Category.assoc,← L.add,
    show b + (L.ratio (f ≫ g) p + (a - b + c)) = L.ratio (f ≫ g) p + (a+c) by abel,
    L.add,← Category.assoc,L.recover,L.add]
  rw [← Category.assoc (f ≫ _) g,Category.assoc f _ g,hg.apply]
  simp only [Category.assoc]

end Band

end SHIGURE.Banded
