import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheaf
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientAffineEvaluation

/-! # Arithmetic of actual points in a free frame

The original point coordinates read a linear basis coordinate followed by the
spectrum ring isomorphism. The latter sends the scalar of the pulled-back
section to the image under the given algebra structure on the test ring.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} [IsAffine X] {sig : Signature.{u}}

/-- The structure map of the spectrum test acts on global scalars by the given algebra map. -/
theorem freeChartTest_scalar (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S] (a : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso (.of S)).hom.hom
      ((sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S).appTop.hom a) =
        algebraMap Γ(X, ⊤) S a := by
  let g := sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S
  have hg : g.appTop = g.appLE ⊤ ⊤ (by simp) := Scheme.Hom.app_eq_appLE g (U := ⊤)
  rw [show (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S).appTop = _ from hg]
  exact coefficientAffineAlgebraTest_scalar ⟨⊤, isAffineOpen_top X⟩ S a

namespace SheafPolynomialStructure

variable {k : Type u} [CommRing k] [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  (A : SheafPolynomialStructure X sig) (c : k →+* Γ(X, ⊤))
  (rank : sig.SortType → ℕ) (d : PrimitiveDegreeBounds sig) (bounded : A.HasDegreeBounds d.toSheaf)
  (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.carrier s)
  (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S]

/-- A coordinate of the actual structure map reads the top section in the pulled frame. -/
theorem freeChartTestStructureMap_coordinate (t : sig.SortType)
    (x : ModulePoint (A.carrier t) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S))
    (j : Fin (rank t)) :
    (A.freeChartTestStructureMap rank d bounded frame S).onSort t x j =
      (Scheme.ΓSpecIso (.of S)).hom.hom
        ((coefficientAffinePullbackBasis (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)
          (A.carrier t) (freeChartCarrier_rank rank A.carrier frame t).1.quasiCoherent
          ⟨⊤, isAffineOpen_top X⟩ ⟨⊤, isAffineOpen_top _⟩
          (coefficientAffineAlgebraTest_inside ⟨⊤, isAffineOpen_top X⟩ S)
          (freeChartCarrierBasis rank A.carrier frame t)).equivFun
          (modulePointTopEquiv (A.carrier t) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S) x)
          ⟨j⟩) := rfl

/-- On every algebra test the original framed point map transports the values of all
Definition 6.1 terms, including nonlinear primitives and scalar multiplication. -/
theorem arithmetic_freeChart {Δ : List sig.SortType} {s : sig.SortType}
    (x : Assignment (fun t => ModulePoint (A.carrier t)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) Δ)
    (p : PolynomialTerm k sig Δ s) :
    (A.freeChartTestStructureMap rank d bounded frame S).onSort s
        ((A.arithmetic c (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).value x p) =
      ((A.toChartNaturalStructure rank d bounded frame).arithmetic c S).value
        (x.map (A.freeChartTestStructureMap rank d bounded frame S).onSort) p := by
  apply CarrierArithmetic.value_map
  · intro t
    funext j
    change _ = (0 : S)
    simp only [freeChartTestStructureMap_coordinate, arithmetic_zero,
      map_zero, Pi.zero_apply]
  · intro t a b
    funext j
    change _ = (A.freeChartTestStructureMap rank d bounded frame S).onSort t a j +
      (A.freeChartTestStructureMap rank d bounded frame S).onSort t b j
    simp only [freeChartTestStructureMap_coordinate, arithmetic_add,
      map_add, Pi.add_apply]
  · intro t r a
    funext j
    change _ = algebraMap Γ(X, ⊤) S (c r) *
      (A.freeChartTestStructureMap rank d bounded frame S).onSort t a j
    simp only [freeChartTestStructureMap_coordinate, arithmetic_scale,
      map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    exact congrArg₂ (fun a b : S => a * b) (freeChartTest_scalar (X := X) S (c r)) rfl

end SheafPolynomialStructure
end SHIGURE.PolynomialRealizations
