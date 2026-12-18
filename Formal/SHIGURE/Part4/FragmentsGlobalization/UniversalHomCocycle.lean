import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomRows

/-! # The residual cochain and its class before and after scalar extension

Proposition 13.7(4). The generator readings give a cocycle for every integer sequence.
The comparison checks the representative as well as its class.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom
variable (R : Type) [CommRing R] [Module R ℤ]

open Protocol Protocol.Prefix Milnor

/-- The cochain sending every relation generator to its assigned integer. -/
def cochain (a : ℕ → ℤ) : (model R).X 1 :=
  Cochain.toSingleMk (K := K R) (X := ModuleCat.of R ℤ) (p := -1)
    ((relationsIso R).hom ≫ ModuleCat.ofHom (Finsupp.lift ℤ R ℕ a))
    (q := 0) (n := 1) (by decide)

/-- The relation values recover every entry of the original sequence. -/
theorem cochain_apply (a : ℕ → ℤ) : relations R (cochain R a) = a :=
  (relations R).apply_symm_apply a

/-- Regard this cochain as a cocycle in the actual Hom complex. -/
def closed (a : ℕ → ℤ) : Closed (model R) 1 :=
  ⟨cochain R a,by
    haveI := ModuleCat.isZero_iff_subsingleton.mp (outside R (1+1) (by decide) (by decide))
    exact Subsingleton.elim _ _⟩

/-- Its image in D is the specified sequence itself. -/
theorem mapped (a : ℕ → ℤ) : (iso R).hom.f 1 (closed R a).val = (Pair.row rowsMap a).val :=
  congrArg (Pair.target rowsMap).symm (cochain_apply R a)

/-- The actual induced cohomology map recovers the specified class. -/
theorem on_class (a : ℕ → ℤ) :
    HomologicalComplex.homologyMap (iso R).hom 1
      (project _ _ (closed R a)) = classMap a :=
  (project_map _ _ _).trans (congrArg (project globalComplex 1)
    (Subtype.ext (mapped R a) : onCycles (iso R).hom 1 (closed R a) = Pair.row rowsMap a))

end ProductHom

end SHIGURE.Universal
