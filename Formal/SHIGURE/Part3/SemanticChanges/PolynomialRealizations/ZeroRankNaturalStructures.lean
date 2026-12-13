import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels

/-! # Existence and uniqueness of zero-rank natural structures on any signature -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.DegenerateModelExamples

open CategoryTheory MvPolynomial

/-- Zero-rank output carriers permit every primitive, even with infinitely many symbols. -/
def zeroRankNatural (R : Type u) [CommRing R] (sig : Signature.{u}) :
    NaturalStructure R sig (fun _ => 0) where
  total _ :=
    { app := fun _ _ _ _ i => Fin.elim0 i.down
      naturality := fun _ _ i => Fin.elim0 i.down }
  quantity _ :=
    { app := fun _ _ _ _ i => Fin.elim0 i.down
      naturality := fun _ _ i => Fin.elim0 i.down }

/-- Empty output coordinates force uniqueness of the independent semantic primitives. -/
theorem zeroRank_natural_eq {R : Type u} [CommRing R] {sig : Signature.{u}}
    (A B : NaturalStructure R sig (fun _ => 0)) : A = B := by
  apply NaturalStructure.ext
  · funext f
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro S inst alg
    funext x i
    exact Fin.elim0 i.down
  · funext q
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro S inst alg
    funext x i
    exact Fin.elim0 i.down

end SHIGURE.PolynomialRealizations.DegenerateModelExamples
