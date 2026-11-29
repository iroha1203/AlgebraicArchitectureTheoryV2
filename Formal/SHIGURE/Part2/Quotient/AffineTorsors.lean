import Formal.SHIGURE.Part2.Quotient.SchemeTorsors
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Formal.SHIGURE.Part2.Schemes.FppfAlgebraDescent
import Formal.SHIGURE.Part2.Schemes.AffineSchemeAlgebraIso

/-! # Affine local total spaces of native torsors

For the quotient geometry of Theorem 6.7, an affine group gives actual
affine torsor projections after the original fppf trivialization.

## Implementation notes

Affineness is transported across the actual equivariant scheme
isomorphisms in local triviality. It is proved as a property of the
native total-space projections and is not included in torsor data.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section
universe u v

/-- The actual trivializations of a torsor under an affine group give
an fppf cover on which every total-space projection is affine. This
supports the relative-spectrum construction in Theorem 6.7. -/
theorem RightTorsor.exists_fppfCover_affine_pullbacks
    {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) [IsAffineHom G.X.hom] :
    ∃ cover : SchemeDescent.FppfCover.{u,u} T.left, ∀ i,
      IsAffineHom (pullback.snd P.total.hom (cover.f i)) := by
  obtain ⟨cover, trivial⟩ := P.locallyTrivial
  refine ⟨cover, fun i => ?_⟩
  obtain ⟨e⟩ := trivial i
  let H := groupBaseChange (groupBaseChange G T.hom) (cover.f i)
  haveI : IsAffineHom H.X.hom := by
    change IsAffineHom (pullback.snd (pullback.snd G.X.hom T.hom) (cover.f i))
    exact MorphismProperty.pullback_snd _ _
      (MorphismProperty.pullback_snd G.X.hom T.hom inferInstance)
  haveI : IsIso e.iso.hom.left := (Over.forget _).map_isIso e.iso.hom
  have he : e.iso.hom.left ≫ H.X.hom =
      pullback.snd P.total.hom (cover.f i) := e.iso.hom.w
  rw [← he]
  infer_instance

/-- On an actual fppf trivialization, each torsor pullback is the
relative spectrum of its own quasi-coherent functions algebra. The
algebras and recovery isomorphisms are both constructed. -/
theorem RightTorsor.exists_fppfCover_relativeSpec_models
    {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) [IsAffineHom G.X.hom] :
    ∃ cover : SchemeDescent.FppfCover.{u,u} T.left, ∀ i,
      ∃ C : SchemeDescent.QuasiCoherentAlgebra (cover.X i),
        Nonempty (Over.mk (pullback.snd P.total.hom (cover.f i)) ≅ Over.mk C.projection) := by
  obtain ⟨cover, affine⟩ := P.exists_fppfCover_affine_pullbacks
  refine ⟨cover, fun i => ?_⟩
  letI := affine i
  exact ⟨SchemeDescent.QuasiCoherentAlgebra.ofAffine
    (pullback.snd P.total.hom (cover.f i)),
    ⟨(SchemeDescent.QuasiCoherentAlgebra.recoverAffineOverIso _).symm⟩⟩

/-- The total space reconstructed from ordinary actual algebra descent
data. This is the relative-spectrum step in effective torsor descent;
no global scheme or local recovery is supplied as an input. -/
def affineTotalOfAlgebraDatum
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) :
    SchemeDescent.QuasiCoherentAlgebra T :=
  SchemeDescent.QuasiCoherentAlgebra.ofSheaf
    (SchemeDescent.algebraDescendedObject cover D).obj
    (SchemeDescent.algebraDescendedObject cover D).property

/-- The effective algebra counit on one original cover member,
retaining the ordinary local algebra as its target. -/
private def algebraDatumCounit
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) (i : cover.I₀) :
    (SchemeDescent.pullbackAlgebra (cover.f i)).obj
      (SchemeDescent.algebraDescendedObject cover D).obj ≅ (D.obj i).obj where
  hom := ((SchemeDescent.algebraDescendedComparisonIso cover D).hom.hom i).hom
  inv := ((SchemeDescent.algebraDescendedComparisonIso cover D).inv.hom i).hom
  hom_inv_id := congrArg (fun e => (e.hom i).hom)
    (SchemeDescent.algebraDescendedComparisonIso cover D).hom_inv_id
  inv_hom_id := congrArg (fun e => (e.hom i).hom)
    (SchemeDescent.algebraDescendedComparisonIso cover D).inv_hom_id

/-- The algebra of each actual scheme pullback of the reconstructed
total space is the original local algebra. The comparison uses the
native affine pullback pushout and the effective algebra counit. -/
def affineTotalOfAlgebraDatum_localAlgebraIso
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) (i : cover.I₀) :
    SchemeDescent.directImageStructure
      (pullback.snd (affineTotalOfAlgebraDatum cover D).projection (cover.f i)) ≅
        (D.obj i).obj :=
  (SchemeDescent.squareAlgebraIso
    (IsPullback.of_hasPullback (affineTotalOfAlgebraDatum cover D).projection (cover.f i))).symm ≪≫
    (SchemeDescent.pullbackAlgebra (cover.f i)).mapIso
      (SchemeDescent.QuasiCoherentAlgebra.ofSheaf_algebraSheafIso
        (SchemeDescent.algebraDescendedObject cover D).obj
        (SchemeDescent.algebraDescendedObject cover D).property) ≪≫
    algebraDatumCounit cover D i

/-- Every affine local total scheme with its original functions algebra
is recovered by the actual pullback of the constructed relative
spectrum. This is local effectiveness, not an assumed recovery map. -/
def affineTotalOfAlgebraDatum_localSchemeIso
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) (i : cover.I₀)
    {P : Scheme.{u}} (p : P ⟶ cover.X i) [IsAffineHom p]
    (algebra : (D.obj i).obj ≅ SchemeDescent.directImageStructure p) :
    Over.mk p ≅ Over.mk
      (pullback.snd (affineTotalOfAlgebraDatum cover D).projection (cover.f i)) :=
  SchemeDescent.QuasiCoherentAlgebra.affineIsoOfAlgebraIso _ _
    (affineTotalOfAlgebraDatum_localAlgebraIso cover D i ≪≫ algebra)

/-- The local recovery isomorphism has exactly the algebra coordinate
constructed from the descent counit; its provenance is actual pullback
on functions, including on nonaffine cover members. -/
theorem affineTotalOfAlgebraDatum_localSchemeIso_coordinate
    {T : Scheme.{u}} (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : SchemeDescent.FppfAlgebraDescentData cover) (i : cover.I₀)
    {P : Scheme.{u}} (p : P ⟶ cover.X i) [IsAffineHom p]
    (algebra : (D.obj i).obj ≅ SchemeDescent.directImageStructure p) :
    SchemeDescent.directImageStructureMap
      (affineTotalOfAlgebraDatum_localSchemeIso cover D i p algebra).hom =
        (affineTotalOfAlgebraDatum_localAlgebraIso cover D i).hom ≫ algebra.hom := by
  rw [← SchemeDescent.QuasiCoherentAlgebra.affineHomEquiv_eq]
  exact SchemeDescent.QuasiCoherentAlgebra.affineIsoOfAlgebraIso_hom _ _ _

end

end SHIGURE.StackGeometry
