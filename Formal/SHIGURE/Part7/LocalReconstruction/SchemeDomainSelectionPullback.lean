import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainPullback
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainSelection

/-! # Flat pullback and declaration selection in Theorem 22.2a(1)

## Implementation notes

Flatness in Setting 10.1 ensures that the pulled back embeddings are
still monic. Use the Chapter 6 comparison on the whole expanded signature
to keep the maps on both auxiliary sorts. The two orders of selection
and pullback have specified assembly comparisons. Using full faithfulness
to lift the square between them avoids choosing representatives of the
resulting subobjects and gives an equality of natural isomorphisms.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded expandedNames)
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)

variable {σ τ : Signature.{u}} (n : SignatureNames σ τ) {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]

/-- The Chapter 6 square restricts to all models and linear arrows of
Setting 10.1 along any flat change of scheme. -/
def restrictionPullback :
    restriction n X ⋙ DomainCover.pull σ f ≅ DomainCover.pull τ f ⋙ restriction n Y :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    ((schemeStructureRestrictionPullbackIso (expandedNames n) f).app A.obj))
    (fun m => ObjectProperty.hom_ext _
      ((schemeStructureRestrictionPullbackIso (expandedNames n) f).hom.naturality m.hom))

/-- The full primitive comparison includes the maps on each domain,
the ambient copy of its input tensor and every original carrier. -/
theorem restrictionPullback_hom (A : SHIGURE.TensorDomains.Model X τ) :
    ((restrictionPullback n f).hom.app A).hom =
      (schemeStructureRestrictionPullbackIso (expandedNames n) f).hom.app A.obj := rfl

/-- At every selected sort the two orders act on the very same pulled
back sheaf, and the comparison acts by its identity map. -/
theorem restrictionPullback_on_sort (A : SHIGURE.TensorDomains.Model X τ)
    (s : (expanded σ).SortType) :
    ((restrictionPullback n f).hom.app A).hom.hom.onSort s =
      𝟙 ((Scheme.Modules.pullback f).obj (A.obj.obj.carrier ((expandedNames n).onSort s))) := rfl

/-- Assemble after selecting and then pulling back. The strict selection
square identifies the source of the native pullback comparison. -/
def selectThenPullAssembly :
    (select n X ⋙ pullback f) ⋙ assembly Y σ ≅
      assembly X τ ⋙ restriction n X ⋙ DomainCover.pull σ f :=
  isoWhiskerLeft (select n X) (pullComparison f) ≪≫
    isoWhiskerRight (eqToIso (select_squares n X).2) (DomainCover.pull σ f)

/-- Assemble after pulling back and then selecting. The comparison on
the original signature retains the chosen slots at the new scheme. -/
def pullThenSelectAssembly :
    (pullback f ⋙ select n Y) ⋙ assembly Y σ ≅
      assembly X τ ⋙ DomainCover.pull τ f ⋙ restriction n Y :=
  isoWhiskerLeft (pullback f) (eqToIso (select_squares n Y).2) ≪≫
    isoWhiskerRight (pullComparison f) (restriction n Y)

/-- For Theorem 22.2a(1), lift the native restriction square to all
section graphs by the fully faithful assembly on the target scheme. -/
def selectPullback : select n X ⋙ pullback f ≅ pullback f ⋙ select n Y :=
  ((fullyFaithful Y σ).whiskeringRight (Tables X τ)).preimageIso
    (selectThenPullAssembly n f ≪≫ isoWhiskerLeft (assembly X τ) (restrictionPullback n f) ≪≫
      (pullThenSelectAssembly n f).symm)

/-- Lifting a square through fully faithful assembly recovers its
given comparison after composing with the target identification. -/
private theorem assembly_preimage {C D E : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    {F G : C ⥤ D} {A : D ⥤ E} (h : A.FullyFaithful) {K L : C ⥤ E}
    (e : F ⋙ A ≅ K) (s : K ≅ L) (d : G ⋙ A ≅ L) :
    isoWhiskerRight ((h.whiskeringRight C).preimageIso (X := F) (Y := G)
      (e ≪≫ s ≪≫ d.symm)) A ≪≫ d = e ≪≫ s := by
  have p : isoWhiskerRight ((h.whiskeringRight C).preimageIso (X := F) (Y := G)
      (e ≪≫ s ≪≫ d.symm)) A = e ≪≫ s ≪≫ d.symm :=
    ((h.whiskeringRight C).isoEquiv (X := F) (Y := G)).apply_symm_apply _
  rw [p, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- Theorem 22.2a(1) for the mixed square. After the two specified
assembly comparisons the local isomorphism is exactly the restriction
of the original Chapter 6 isomorphism, naturally in every table. -/
theorem selectPullback_assembly :
    isoWhiskerRight (selectPullback n f) (assembly Y σ) ≪≫ pullThenSelectAssembly n f =
      selectThenPullAssembly n f ≪≫ isoWhiskerLeft (assembly X τ) (restrictionPullback n f) :=
  assembly_preimage (fullyFaithful Y σ) (selectThenPullAssembly n f)
    (isoWhiskerLeft (assembly X τ) (restrictionPullback n f)) (pullThenSelectAssembly n f)

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
