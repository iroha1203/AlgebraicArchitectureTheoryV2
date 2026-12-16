import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverGluing

/-! # Recovery of the quadratic state collapse over the two integer charts -/

noncomputable section
namespace SHIGURE.PolyCover.Example
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SheafPolynomialQuadraticExamples ActualModelExamples SheafPolynomialTwoThreeDescentExamples

/-- A change of local coordinates preserves the zero state map and the
identity on the shared parameter. -/
private theorem transport_readout {X : Scheme}
    {A B : SheafPolynomialModel X theory (fun _ => 1) quadraticBounds}
    (a : A ⟶ A) (b : B ⟶ B) (e : A ⟶ B) (he : IsIso e)
    (comm : a ≫ e = e ≫ b) (hb : b.onSort .state = 0 ∧ b.onSort .parameter = 𝟙 _) :
    a.onSort .state = 0 ∧ a.onSort .parameter = 𝟙 _ := by
  have iso (s : signature.SortType) : IsIso (e.onSort s) :=
    (sheafPolynomialCarrier (X := X) (T := theory) (n := fun _ => 1)
      (d := quadraticBounds) s).map_isIso e
  constructor
  · haveI := iso .state
    apply (cancel_mono (e.onSort .state)).mp
    rw [zero_comp, ← sheafPolynomial_comp_onSort, comm, sheafPolynomial_comp_onSort,
      hb.1, comp_zero]
  · haveI := iso .parameter
    apply (cancel_mono (e.onSort .parameter)).mp
    rw [Category.id_comp, ← sheafPolynomial_comp_onSort, comm, sheafPolynomial_comp_onSort,
      hb.2]
    exact Category.comp_id _

/-- The recovered endomorphism itself restricts to zero on the state
and to the identity on the parameter on both charts, before reframing. -/
theorem recoveredCollapse_readout (i : Fin 2) :
    let a := (globalMap actualEquations (fun _ => 1) quadraticBounds localCover collapse).pullback
      (localMap i)
    a.onSort .state = 0 ∧ a.onSort .parameter = 𝟙 _ := by
  let e := effective actualEquations (fun _ => 1) quadraticBounds localCover framedPair
  exact transport_readout _ (collapse.hom.hom i) (e.hom.hom.hom i)
    ((CoeffPairs.isIso_iff e.hom).mp e.isIso_hom i)
    (globalMap_app actualEquations (fun _ => 1) quadraticBounds localCover collapse i)
    (collapse_readout i)

/-- An inverse over the integers would give an inverse of the prescribed
pairwise collapse through the effective comparison. -/
theorem recoveredCollapse_not_isIso :
    ¬ IsIso (globalMap actualEquations (fun _ => 1) quadraticBounds localCover collapse) := by
  intro h
  apply contrast.2
  exact IsIso.of_isIso_fac_left
    (globalMap_square actualEquations (fun _ => 1) quadraticBounds localCover collapse).symm

/-- Collapsing the state only on D(2) cannot arise from a morphism on
the actual pairwise datum. Extension to all tests would force the
forbidden compatibility on D(6). -/
theorem no_one_sided_collapse :
    ¬ ∃ m : framedPair ⟶ framedPair, ∀ i : Fin 2, m.hom.hom i = badLocalCollapse i := by
  rintro ⟨m, hm⟩
  let e := CoeffPairs.recover localData
  let k : localData ⟶ localData := e.inv ≫ m.hom ≫ e.hom
  have hk (i : Fin 2) : k.hom i = badLocalCollapse i :=
    (Category.id_comp (m.hom.hom i ≫ 𝟙 _)).trans ((Category.comp_id _).trans (hm i))
  apply badMixed_not_compatible
  intro s Y q i j p r hp hr
  change (Scheme.Modules.pullback p).map ((badLocalCollapse i).onSort s) ≫ _ =
    _ ≫ (Scheme.Modules.pullback r).map ((badLocalCollapse j).onSort s)
  rw [← hk i, ← hk j]
  exact moduleDatumMap_comm localCover ((strongTransDescentFunctor
    (polynomialCarrierStrongTrans theory (fun _ => 1) quadraticBounds s) localMap).map k)
    q p r hp hr

end SHIGURE.PolyCover.Example
