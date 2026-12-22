import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCover
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientSections
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientTests

/-! # Comparing each local polynomial substitution with an actual sheaf map

## Implementation notes

One chart uses a free frame for the input and a possibly different free
frame for the output. First remove both frames from the polynomial
substitution. Next use the localization and tensor identifications on
sections. This gives a ring map on the principal open directly from the
two original finite tables. The proof on global elements identifies the
same operation obtained by restriction of the global algebra-sheaf map.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open SchemeDescent SchemeDescent.AffineAlgebraIdeals
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] (P : Presentation R) (f : R)

namespace Presentation

/-- Coordinate classes of the equation carrier after principal localization
are literally the local functions of the original quotient algebra sheaf. -/
def sections : (P.change (Localization.Away f)).Coord ≃+* Affine.Sections R P.Coord f :=
  (P.tensorEquiv (Localization.Away f)).symm.toRingEquiv.trans
    (Affine.tensorSections R P.Coord f)

/-- This identification preserves the global-to-local maps. -/
theorem sections_mapCoord (x : P.Coord) :
    P.sections f (P.mapCoord (Localization.Away f) x) =
      algebraMap P.Coord (Affine.Sections R P.Coord f) x := by
  change Affine.tensorSections R P.Coord f
    ((P.tensorEquiv (Localization.Away f)).symm (P.mapCoord (Localization.Away f) x)) = _
  rw [tensorEquiv_symm_mapCoord, Affine.tensorSections_one]

/-- Restricting a base coefficient agrees with specializing the coefficient first. -/
theorem mapCoord_scalar (S : Type u) [CommRing S] [Algebra R S] (r : R) :
    P.mapCoord S (algebraMap R P.Coord r) =
      algebraMap S (P.change S).Coord (algebraMap R S r) :=
  (P.mapCoord S).commutes r

end Presentation

namespace Frame

variable {P} {Q : Presentation R} {f}
  (B : Frame (P.change (Localization.Away f))) (C : Frame (Q.change (Localization.Away f)))

/-- The free coordinate quotient is a ring of actual sections on this open. -/
def chartSections :
    B.free.Coord ≃+* Affine.Sections R P.Coord f :=
  B.coord.symm.toRingEquiv.trans (P.sections f)

/-- Specialization in intrinsic coordinates followed by a frame gives the
correct restriction of the class, independently of the frame. -/
theorem chartSections_coord (x : P.Coord) :
    B.chartSections (B.coord (P.mapCoord (Localization.Away f) x)) =
      algebraMap P.Coord (Affine.Sections R P.Coord f) x := by
  change P.sections f (B.coord.symm (B.coord _)) = _
  rw [AlgEquiv.symm_apply_apply, Presentation.sections_mapCoord]

/-- Pullback on sections read solely from a polynomial graph in these frames. -/
def onSections (L : Equation.Graph B.free C.free) :
    Affine.Sections R Q.Coord f →+* Affine.Sections R P.Coord f :=
  (B.chartSections.toRingHom.comp L.pull.toRingHom).comp C.chartSections.symm.toRingHom

/-- The values on the actual local coordinate quotient determine the section map. -/
theorem onSections_apply (L : Equation.Graph B.free C.free) (p : C.free.Coord) :
    B.onSections C L (C.chartSections p) = B.chartSections (L.pull p) := by
  change B.chartSections (L.pull (C.chartSections.symm (C.chartSections p))) = _
  rw [RingEquiv.symm_apply_apply]

/-- Reading as a section map loses no local graph observations. -/
theorem onSections_injective : Function.Injective (B.onSections C) := by
  intro L K h
  apply (Equation.Graph.equiv B.free C.free).symm.injective
  apply AlgHom.ext
  intro p
  apply B.chartSections.injective
  change B.chartSections (L.pull p) = B.chartSections (K.pull p)
  rw [← B.onSections_apply C, ← B.onSections_apply C, h]

/-- Arbitrary independently supplied polynomial substitutions preserve all
base coefficients on this chart. -/
theorem onSections_scalar (L : Equation.Graph B.free C.free) (r : R) :
    B.onSections C L (algebraMap Q.Coord (Affine.Sections R Q.Coord f)
      (algebraMap R Q.Coord r)) =
      algebraMap P.Coord (Affine.Sections R P.Coord f) (algebraMap R P.Coord r) := by
  rw [← C.chartSections_coord, ← B.chartSections_coord, onSections_apply,
    Presentation.mapCoord_scalar, Presentation.mapCoord_scalar,
    C.coord.commutes, B.coord.commutes, L.pull.commutes]

/-- Restrict a global graph to this open and write it in the prescribed bases. -/
def restrict (G : Graph P Q) : Equation.Graph B.free C.free :=
  B.graphs C (G.change (Localization.Away f))

/-- On each global class, the local polynomial graph computes the intrinsic
pullback followed by restriction. -/
theorem onSections_restrict_global (G : Graph P Q) (q : Q.Coord) :
    B.onSections C (B.restrict C G) (algebraMap Q.Coord (Affine.Sections R Q.Coord f) q) =
      algebraMap P.Coord (Affine.Sections R P.Coord f) (G.pull q) := by
  rw [← C.chartSections_coord, onSections_apply, restrict, graphs_pull]
  change B.chartSections (B.coord ((G.change (Localization.Away f)).pull
    (C.coord.symm (C.coord (Q.mapCoord (Localization.Away f) q))))) = _
  rw [AlgEquiv.symm_apply_apply, Graph.pull_change_mapCoord, chartSections_coord]

/-- Agreement on the entire principal section ring, not only on global classes. -/
theorem onSections_restrict (G : Graph P Q) :
    B.onSections C (B.restrict C G) =
      Affine.localMap R (algebraSheafMap (.of R) Q.Coord G.pull) f := by
  apply Affine.section_ext R Q.Coord f
  intro q
  rw [onSections_restrict_global, Affine.localMap_algebraMap]

/-- Independent frame changes recover the same actual map of sections. -/
theorem onSections_restrict_independent (B' : Frame (P.change (Localization.Away f)))
    (C' : Frame (Q.change (Localization.Away f))) (G : Graph P Q) :
    B.onSections C (B.restrict C G) = B'.onSections C' (B'.restrict C' G) :=
  (B.onSections_restrict C G).trans (B'.onSections_restrict C' G).symm

end Frame

end

end SHIGURE.Reconstruction.ProjectiveEquation
