import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialModelCategory
import Formal.SHIGURE.Part7.LocalReconstruction.QuotientComposition
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCategory

/-! # Natural polynomial inputs for Theorem 22.5

Both polynomial readings use the coefficient and signature hypotheses
of the corresponding semantic categories. The rows carry all comparisons,
including maps between different ranks. The displayed formulas test the
two directions of a fixed identification on the original model maps.

## Implementation notes

The model category of each polynomial coefficient scheme in §22.2 supplies all Hom
sets. Using only fixed-rank linear automorphisms would prevent Theorem 22.5 from
reading changes between distinct ranks or singular maps.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative

open AlgebraicGeometry CategoryTheory PolynomialRealizations

namespace Modes

variable (R : Type u) [CommRing R] (T : Theory.{u})
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The natural polynomial mode over the original ring. -/
def polynomial : Row (NaturalModels R T) :=
  Row.ofEquivalence (Polynomial.ModelTable.equivalence R T)

/-- Evaluating the two graphs at any test algebra recovers both maps. -/
theorem polynomial_mark {a b : NaturalModels R T} (α : a ≅ b)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.signature.SortType)
    (x : Fin (a.1 s) → S) (y : Fin (b.1 s) → S) :
    Polynomial.ModelTable.Hom.app ((polynomial R T).reading.functor.map α.hom) S s x =
      α.hom.val.app S s x ∧
    Polynomial.ModelTable.Hom.app ((polynomial R T).reading.functor.map α.inv) S s y =
      α.inv.val.app S s y :=
  ⟨Polynomial.ModelTable.readHom_apply α.hom S s x,
    Polynomial.ModelTable.readHom_apply α.inv S s y⟩

/-- On equation subfunctors the row uses all test algebras, so rank,
membership and the induced quotient maps are retained. -/
def equations : Row (Equation.Presentation R) := Row.ofEquivalence (Equation.equivalence R)

/-- Reading a fixed identification recovers the two algebra maps on the
quotients themselves, with no choice of polynomial representatives. -/
theorem equations_mark {a b : Equation.Presentation R} (α : a ≅ b) :
    (equations R).reading.inverse.map ((equations R).reading.functor.map α.hom) = α.hom ∧
    (equations R).reading.inverse.map ((equations R).reading.functor.map α.inv) = α.inv :=
  ⟨Equation.Graph.pull_read α.hom,Equation.Graph.pull_read α.inv⟩

variable (X : Scheme.{u})

/-- The locally free form uses the original sheaf model category. -/
def polynomialSheaf : Row (LocallyFreePolynomialModels X T) :=
  Row.ofEquivalence (SheafPolynomial.ModelTable.equivalence X T)

/-- The fixed identification is retained as the pair of original linear maps. -/
theorem polynomialSheaf_mark {a b : LocallyFreePolynomialModels X T} (α : a ≅ b)
    (s : T.signature.SortType) :
    (SheafPolynomial.ModelTable.Hom.assemble
      ((polynomialSheaf T X).reading.functor.map α.hom)).onSort s = α.hom.onSort s ∧
    (SheafPolynomial.ModelTable.Hom.assemble
      ((polynomialSheaf T X).reading.functor.map α.inv)).onSort s = α.inv.onSort s :=
  ⟨SheafPolynomial.ModelTable.reading_onSort α.hom s,
    SheafPolynomial.ModelTable.reading_onSort α.inv s⟩

end Modes

end SHIGURE.Reconstruction.Relative
