import Formal.SHIGURE.Part4.HomologicalFoundations.GridAlternating
import Formal.SHIGURE.Part4.HomologicalFoundations.GridShort
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleExact

/-! # The three total complexes for the tower k → B → A (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory Opposite Simplicial Grid
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Exactness of the two induced chain maps in each bidegree is precisely
the exactness on forms proved at that stage of the resolution. -/
theorem alternating_exact (i j : ℕ) :
    Function.Exact (component ((alternating A).map (firstMap f)) i j)
      (component ((alternating A).map (secondMap f)) i j) :=
  (resolution_short_exact f (op ⦋i⦌, op ⦋j⦌)).2.1

/-- The sequence before comparing its three terms with cotangent complexes. -/
def totalSequence : ShortComplex (ChainComplex (ModuleCat.{u} A) ℕ) :=
  sequence ((alternating A).map (firstMap f)) ((alternating A).map (secondMap f))
    (alternating_exact f)

/-- Short exactness for all compositions k → B → A without flatness.
The first and last terms use the differentials of the base and relative
stages respectively, and the middle uses the absolute differentials. -/
theorem totalSequence_shortExact : (totalSequence f).ShortExact :=
  sequence_shortExact _ _ (fun i j => (resolution_short_exact f (op ⦋i⦌, op ⦋j⦌)).1)
    (alternating_exact f) (fun i j => (resolution_short_exact f (op ⦋i⦌, op ⦋j⦌)).2.2)

end SHIGURE.Transitivity
