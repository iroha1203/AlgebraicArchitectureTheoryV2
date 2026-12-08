import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePinFunctor
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery

/-! # Native endpoint isomorphisms carry full original module pins -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory SemanticChanges PolynomialRealizations
open LocallyFreePolynomialModels

variable {X : Scheme.{u}} {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (e : A ≅ B) (s : A.base.obj.signature.SortType)

/-- The state component of the full native comparison at the original
sort, with the actual qualification of its target sort. -/
noncomputable def carrierIsoOfTotalIso :
    A.fiber.str.carrier s ≅ B.fiber.str.carrier (Theory.sortMap e.hom.base.hom s) :=
  (LocallyFreePolynomialModels.carrier (X := X) (T := A.base.obj) s).mapIso
    (TotalEndpointIso.ofIso e).stateIso ≪≫
      eqToIso (pullback_carrier e.hom.base B.fiber s)

/-- The forward component agrees with the native pin functor's arrow. -/
theorem carrierIsoOfTotalIso_hom :
    (carrierIsoOfTotalIso e s).hom =
      e.hom.fiber.onSort s ≫ eqToHom (pullback_carrier e.hom.base B.fiber s) := by
  change (TotalEndpointIso.ofIso e).stateIso.hom.onSort s ≫
    eqToHom (pullback_carrier e.hom.base B.fiber s) = _
  rw [TotalEndpointIso.ofIso_stateIso_hom]

/-- A full named pin remains a full frame when acted on by the actual
whole fixed-endpoint identification. -/
theorem isIso_map_of_full {M : X.Modules} (p : Points M A) (full : IsIso p.2) :
    IsIso ((functor M).map e.hom p).2 := by
  rcases p with ⟨s, h⟩
  letI : IsIso h := full
  change IsIso ((h ≫ e.hom.fiber.onSort s) ≫ eqToHom (pullback_carrier e.hom.base B.fiber s))
  rw [Category.assoc, ← carrierIsoOfTotalIso_hom e s]
  infer_instance

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
