import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomSupport
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomSigns
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolGlobal

/-! # Identification with the original global row complex

Proposition 13.7(4). The actual product complex in (13.4) uses all sequences.
The degreewise calculation of the differential supplies the only
nontrivial chain condition.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom
variable (R : Type) [CommRing R] [Module R ℤ]

open Protocol Protocol.Prefix

/-- Identify the variable term with degree zero of the original system. -/
def zeroIso : (model R).X 0 ≅ globalComplex.X 0 :=
  ((changes R).trans (Pair.source rowsMap).symm).toIntLinearEquiv.toModuleIso

/-- Identify the residual term with degree one of the original system. -/
def oneIso : (model R).X 1 ≅ globalComplex.X 1 :=
  ((relations R).trans (Pair.target rowsMap).symm).toIntLinearEquiv.toModuleIso

/-- The sign computation gives precisely the chain map condition. -/
theorem square : (zeroIso R).hom ≫ globalComplex.d 0 1 =
    (model R).d 0 1 ≫ (oneIso R).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (Pair.target rowsMap).injective
  change Pair.target rowsMap (globalComplex.d 0 1 ((Pair.source rowsMap).symm (changes R x))) =
    Pair.target rowsMap ((Pair.target rowsMap).symm (relations R ((dual R).d 0 1 x)))
  rw [Pair.differential,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,differential]

/-- All other components are forced by the support calculation. -/
def atDegree (i : ℤ) : (model R).X i ≅ globalComplex.X i :=
  if h : i = 0 then h ▸ zeroIso R
  else if k : i = 1 then k ▸ oneIso R
  else (outside R i h k).iso (absent_row i h k)

/-- The actual Hom complex of the free model computes the product complex D. -/
def iso : model R ≅ globalComplex := by
  refine HomologicalComplex.Hom.isoOfComponents (atDegree R) ?_
  intro i j hij
  change i + 1 = j at hij
  by_cases h : i = 0
  · subst i
    subst j
    exact square R
  by_cases k : i = 1
  · exact (absent_row j (by omega) (by omega)).eq_of_tgt _ _
  exact (outside R i h k).eq_of_src _ _

/-- The change coordinates of the comparison in Proposition 13.7(4)
are evaluations on all free generators in degree zero. -/
theorem iso_hom_f_zero : (iso R).hom.f 0 = (zeroIso R).hom := rfl

/-- The relation component keeps the sign of the prescribed cochain. -/
theorem iso_hom_f_one : (iso R).hom.f 1 = (oneIso R).hom := rfl

end ProductHom

end SHIGURE.Universal
