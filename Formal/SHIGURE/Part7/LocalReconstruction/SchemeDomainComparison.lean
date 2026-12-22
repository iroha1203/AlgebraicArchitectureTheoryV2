import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafModelComparison
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainPullback

/-! # Comparing assembly with the flat constraints of Setting 10.1

## Implementation notes

The native changes of scheme are the functors of Part 4. The comparisons
are restrictions of the usual isomorphisms on the expanded tensor
structure. Equality of the two paths in the full subcategory follows
from equality on these structures, so no choice of a quotient or a
trivialization enters the diagrams.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {X Y Z : Scheme.{u}} {σ : Signature.{u}}

/-- Restrict the native identity constraint to quasi-coherent domains. -/
def nativeUnit (X : Scheme.{u}) (σ : Signature.{u}) :
    DomainCover.pull σ (𝟙 X) ≅ 𝟭 (SHIGURE.TensorDomains.Model X σ) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ ((schemeStructurePullbackId X).app A.obj))
    (fun m => ObjectProperty.hom_ext _ ((schemeStructurePullbackId X).hom.naturality m.hom))

/-- The actual comparison between iterated and direct flat pullback on
the expanded signature, including the domain and value maps. -/
def nativeComp (σ : Signature.{u}) (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] :
    DomainCover.pull σ g ⋙ DomainCover.pull σ f ≅ DomainCover.pull σ (f ≫ g) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ ((schemeStructurePullbackComp g f).app A.obj))
    (fun m => ObjectProperty.hom_ext _ ((schemeStructurePullbackComp g f).hom.naturality m.hom))

/-- Reading the table unit through assembly gives the comparison followed by
the native unit on the same domain model. -/
theorem comparison_unit (A : Tables X σ) :
    (assembly X σ).mapIso ((unit X σ).app A) =
      (pullComparison (𝟙 X)).app A ≪≫ (nativeUnit X σ).app ((assembly X σ).obj A) := by
  apply Iso.ext
  exact ObjectProperty.hom_ext _ (TensorTables.assembly_unit A.obj)

/-- Assembly respects the full composition diagram for flat changes. -/
theorem comparison_comp (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] (A : Tables X σ) :
    (assembly Z σ).mapIso ((composite f g).app A) ≪≫ (pullComparison (f ≫ g)).app A =
      ((pullComparison f).app ((pullback g).obj A) ≪≫
        (DomainCover.pull σ f).mapIso ((pullComparison g).app A)) ≪≫
      (nativeComp σ f g).app ((assembly X σ).obj A) := by
  apply Iso.ext
  exact ObjectProperty.hom_ext _ (TensorTables.assembly_composite f g A.obj)

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
