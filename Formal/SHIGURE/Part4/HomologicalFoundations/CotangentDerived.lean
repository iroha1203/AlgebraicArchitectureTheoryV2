import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Computing derived Hom from the full cotangent complex (C.1)

The cohomology of the ordinary Hom complex maps to morphisms in the
derived category. K-projectivity of the explicit normalized source makes
this additive comparison bijective for arbitrary coefficient complexes.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory CochainComplex DerivedCategory
universe u w
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Appendix C.1, with M placed in degree zero. The integer grading records
all cohomology groups of the derived Hom complex. -/
abbrev extGroup (M : ModuleCat.{u} A) (n : ℤ) :=
  (HomComplex (cochain A) ((CochainComplex.singleFunctor _ 0).obj M)).homology n

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- From the cohomology of the ordinary Hom complex to morphisms in
the derived category, for any coefficient complex. -/
def derivedHomEquiv (L : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    (HomComplex (cochain A) L).homology n ≃+
      (Q.obj (cochain A) ⟶ Q.obj (L⟦n⟧)) := by
  letI := cochain_isKProjective A
  let E := quotientCompQhIso (ModuleCat.{u} A)
  refine (HomComplex.homologyAddEquiv (cochain A) L n).trans
    (HomComplex.CohomologyClass.homAddEquiv.trans ?_)
  let e := AddEquiv.ofBijective Qh.mapAddHom
    (CochainComplex.IsKProjective.Qh_map_bijective (cochain A)
      ((HomotopyCategory.quotient _ _).obj (L⟦n⟧)))
  refine e.trans ⟨Iso.homCongr (E.app (cochain A)) (E.app (L⟦n⟧)), ?_⟩
  intro x y
  simp [Iso.homCongr, Preadditive.add_comp, Preadditive.comp_add]

/-- The Ext group of C.1 as a group of morphisms into a shifted module. -/
def extGroupEquiv (M : ModuleCat.{u} A) (n : ℤ) :
    extGroup A M n ≃+
      (Q.obj (cochain A) ⟶ Q.obj (((CochainComplex.singleFunctor _ 0).obj M)⟦n⟧)) :=
  derivedHomEquiv A _ n

end SHIGURE.Cotangent
