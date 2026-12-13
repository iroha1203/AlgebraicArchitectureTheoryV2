import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNamedFixedC2
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverC2Counit

/-! # The given original fixed cover family and the same whole C2 counit -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations

variable {X : Scheme.{u}} {S : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    {m : S.signature.SortType → ℕ} {dS : SheafPolynomialDegreeBounds S.signature}
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (Eqn : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
    (cover : FppfCover.{u,v} X) (F : SheafPolynomialModel X S m dS)
    (M : SheafPolynomialModel X (equationTheory Eqn) rank d) (a : Interpretation S (equationTheory Eqn))
    (L : ActualCoverEndpoint a cover F M)

/-- Use the given model's fppf restrictions as the vertex datum for fixed-mark descent in Theorem
8.6. -/
private noncomputable abbrev datum := actualVertexDatum Eqn rank d cover M

/-- For Theorem 8.6, overlap compatibility of the local endpoint isomorphisms gives a unique mark on
the vertex glued by Proposition 7.9. -/
private theorem effective_exists :
    type_of% (polynomialMixedFixedReduct_existsUnique Eqn rank d cover (datum Eqn rank d cover M) F a L.val
      (IndependentMarkedDiagram.fixedReduct_compatible_on_comparison Eqn rank d cover F M a L.val L.property)) :=
  polynomialMixedFixedReduct_existsUnique Eqn rank d cover (datum Eqn rank d cover M) F a L.val
    (IndependentMarkedDiagram.fixedReduct_compatible_on_comparison Eqn rank d cover F M a L.val L.property)

/-- The marked endpoint is assembled from the given original local family,
on exactly the effective vertex used by the whole original Execution. -/
noncomputable def descentFixedOnCover : SheafPolynomialEndpointIso a F (actualC2Model Eqn rank d cover M) :=
  (effective_exists Eqn rank d cover F M a L).exists.choose

/-- Move the descended fixed endpoint along the same whole C2 vertex counit. -/
noncomputable def fixedCounitOnCover : SheafPolynomialEndpointIso a F M :=
  SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl F) (actualC2Counit Eqn rank d cover M).symm
    (descentFixedOnCover Eqn rank d cover F M a L)

/-- The same fixed endpoint family is read back on every member of the
original supplied cover, including its actual inverse at every sort. -/
theorem fixedCounitOnCover_recovers (r : cover.I₀) :
    (fixedCounitOnCover Eqn rank d cover F M a L).pullback (cover.f r) = L.val r := by
  let c := descentFixedOnCover Eqn rank d cover F M a L
  let ε := actualC2Counit Eqn rank d cover M
  let D := datum Eqn rank d cover M
  apply SheafPolynomialEndpointIso.ext
  funext s
  apply Iso.ext
  let t := a.onSort s
  have read := polynomialMixedFixedReduct_original_recovers Eqn rank d cover D F a L.val c
    (effective_exists Eqn rank d cover F M a L).exists.choose_spec r s
  have vertex := congrArg (fun h => h.hom.onSort t) (actualC2Counit_pullback Eqn rank d cover M r)
  change (Scheme.Modules.pullback (cover.f r)).map (ε.hom.onSort t) =
    (polynomialDescendedLocalModelIso Eqn rank d cover D r).hom.onSort t at vertex
  have vertexRead := vertex.trans (polynomialDescendedLocalModelIso_onSort Eqn rank d cover D r t)
  simp only [fixedCounitOnCover, SheafPolynomialEndpointIso.pullback_onSort, Functor.mapIso_hom,
    SheafPolynomialEndpointIso.conjugateByModelIso_onSort, Functor.mapIso_refl, Functor.mapIso_symm,
    Iso.refl_trans, Iso.symm_symm_eq, Iso.trans_hom]
  change (Scheme.Modules.pullback (cover.f r)).map ((c.onSort s).hom ≫ ε.hom.onSort t) = ((L.val r).onSort s).hom
  rw [Functor.map_comp, vertexRead]
  exact congrArg Iso.hom read

/-- Comparing the effective marked vertex through the original C2 counit
agrees with independent all-Hom fppf effectivity on the exact same cover. -/
theorem fixedCounitOnCover_eq :
    fixedCounitOnCover Eqn rank d cover F M a L = (actualCoverEndpointEquiv a cover).symm L := by
  apply (actualCoverEndpointEquiv a cover).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (funext (fixedCounitOnCover_recovers Eqn rank d cover F M a L))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
