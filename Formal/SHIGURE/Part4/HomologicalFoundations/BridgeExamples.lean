import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeReturn
import Formal.SHIGURE.Part4.HomologicalFoundations.TransExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeStandard

/-! # The projection can have a nonzero kernel (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i : ℕ)

/-- Each new resolution has nontrivial absolute forms in all degrees. -/
theorem layer_nontrivial [Nontrivial A] (T : Tower A) (n : ℕ) :
    Nontrivial ((Tower.absolute A).obj (Third.layer T (n+1))) := by
  letI : Algebra (MvPolynomial (stage T.Q n) k) A := (Third.layer T (n+1)).aug.toAlgebra
  exact ⟨_, _, variable_ne_zero k (stage T.Q n) A 0⟩

/-- Even the first projection kills nonzero chains at every positive degree. -/
theorem return_not_injective [Nontrivial A] (n : ℕ) :
    ¬ Function.Injective ((toOriginal (Relabel.vertical f i)).f (n+1)) := by
  haveI : Nontrivial (((double A).obj (Relabel.vertical f i)).cell 0 (n+1)) :=
    layer_nontrivial (pair f (i+1) 1) (n+1)
  exact augment_not_injective (K := (double A).obj (Relabel.vertical f i))
    (C := (original A).obj (Relabel.vertical f i)) (front _) (front_h _) (front_v _) n

/-- The other projection also has nonzero kernel on chains in every
positive degree, this time on the opposite axis. -/
theorem standard_not_injective [Nontrivial A] (n : ℕ) :
    ¬ Function.Injective ((toStandard (Relabel.vertical f i)).f (n+1)) := by
  haveI : Nontrivial (((double A).obj (Relabel.vertical f i)).cell (n+1) 0) :=
    layer_nontrivial (pair f (i+1) (n+2)) 0
  exact rowAugment_not_injective (K := (double A).obj (Relabel.vertical f i))
    (C := standard A) (back _) (back_v _) (back_h _) n

end SHIGURE.Transitivity.Bridge
