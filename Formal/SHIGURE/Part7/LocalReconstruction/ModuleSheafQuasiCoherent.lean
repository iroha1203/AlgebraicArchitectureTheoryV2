import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafPullback
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingLaws
import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentPullback

/-! # The primitive localization test for quasi-coherence (Theorem 22.2a)

## Implementation notes

For every affine open and every local function, test whether the actual
restriction graph to the corresponding basic open exhibits localization.
The affine criterion of Appendix B uses precisely this restriction map.
The full subcategory therefore retains all comparisons of the tables.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X Y : Scheme.{u}}

/-- Quasi-coherence tested solely on the section modules and their
restriction maps from affine opens to basic opens. -/
def QuasiCoherent (A : Table X) : Prop :=
  ∀ U : X.affineOpens, ∀ r : Γ(X, U.1),
    IsLocalizedModule (Submonoid.powers r)
      (A.restrict (homOfLE (X.basicOpen_le r))).hom

/-- The primitive localization tests are equivalent to quasi-coherence
in the sense of Appendix B, for every scheme. -/
theorem quasiCoherent_iff (A : Table X) :
    QuasiCoherent A ↔ IsQuasiCoherentModule (assemble A) :=
  ⟨fun h U => (hasTildeOn_iff_affineSections_localize U.property (assemble A)).mpr (h U),
   fun h U => (hasTildeOn_iff_affineSections_localize U.property (assemble A)).mp (h U)⟩

/-- The test on the actual section and restriction tables of a sheaf. -/
theorem quasiCoherent_read (M : X.Modules) :
    QuasiCoherent (read M) ↔ IsQuasiCoherentModule M := by
  rw [quasiCoherent_iff, assemble_read]

/-- Quasi-coherence of the table survives arbitrary scheme pullback. -/
theorem QuasiCoherent.pullback {A : Table X} (h : QuasiCoherent A) (f : Y ⟶ X) :
    QuasiCoherent ((ModuleSheaf.pullback f).obj A) := by
  rw [quasiCoherent_iff, assemble_pullback]
  exact ((quasiCoherent_iff A).mp h).pullback

/-- The primitive condition as a full-subcategory property. -/
def quasiTables (X : Scheme.{u}) : ObjectProperty (Table X) := QuasiCoherent

/-- The corresponding category of quasi-coherent module sheaves. -/
def quasiModules (X : Scheme.{u}) : ObjectProperty X.Modules := IsQuasiCoherentModule

/-- Theorem 22.2a on quasi-coherent carriers, with every linear sheaf map. -/
def quasiIso (X : Scheme.{u}) :
    Cat.of (quasiModules X).FullSubcategory ≅ Cat.of (quasiTables X).FullSubcategory :=
  ReadingFunctor.restrictIso (A := assembly X) (P := quasiTables X) (Q := quasiModules X)
    quasiCoherent_iff read assemble_read (fullyFaithful X) read_assemble

end SHIGURE.Reconstruction.ModuleSheaf
