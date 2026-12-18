import Formal.SHIGURE.Part4.DeformationsObstructions.LoopAdditive
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGluing

/-! # Recovery of Proposition 12.7 from Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U} (L : Band D M) (g : Transitions D)
  {A B : Region U} {i j k l : I}

/-- The product of four factors in the correction law is the
original discrepancy plus the ordered differential, with positive sign. -/
theorem additive_formula (hg : Aligned L g) (a : Cochains M 1) (s : Simplex I 2) :
    expression g (additive L a) (overlap_le U s 0) (overlap_le U s 1) (overlap_le U s 2) =
      identify L (overlap_le U s 0)
        (Multiplicative.ofAdd (g.discrepancy L s + delta M 1 a s)) := by
  rw [← formula,correct_additive,discrepancy L, g.formula L hg]
  rfl

/-- Killing all ordered loops by group-valued corrections is
equivalent to vanishing of the abelian degree-two class. -/
theorem vanishing (hg : Aligned L g) :
    (∃ b : Family D, Ordered g b) ↔ g.obstruction L hg = 0 := by
  rw [g.rectify L hg]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := (additive L).surjective b
    exact ⟨a,(ordered_iff g _).mp hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨additive L a,(ordered_iff g _).mpr ha⟩

/-- The global criterion of Proposition 12.7 with the same fixed objects. -/
theorem abelian_gluing (hg : Aligned L g) (eff : Effective D) :
    g.obstruction L hg = 0 ↔ ∃ x : D.G, Nonempty (Identification D x) :=
  (vanishing L g hg).symm.trans (gluing g eff).symm

end SHIGURE.Banded.Loop
