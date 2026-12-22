import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelReconstruction
import Formal.SHIGURE.Part2.MinimalScheme.Geometry

/-!
# The Grassmann presentation of the Hankel tables

The intrinsic-generator construction in §6.6 identifies the valid
public tables of Theorem 23.10 with the maps to the scheme representing
minimal realizations. This identification is natural on test schemes
and is compatible with changes of the written coefficients.

## Implementation notes

We use the actual representing scheme and its universal system from
Part 2. A representing map is unique by identifying two universal
pullbacks through Theorem 23.9, then applying Theorem 6.12.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {k k' : Type u} [CommRing k] [CommRing k']
variable [Fintype S] [∀ s t, Finite (Op s t)]
variable (P : LinearLawPresentation k Op) (p q n : S → ℕ)
variable (T : Over (Spec (CommRingCat.of k)))

/-- The public table of the actual universal pullback at a Grassmann
classifying map. -/
def grassmannTable (f : T ⟶ minimalScheme P p q n) :
    HankelTable T.left Op p q (wordBound n) :=
  publicTable (pullbackSystem f.left (universalMinimalSystem P p q n)) (wordBound n)

/-- Every Grassmann classifying map supplies a table passing the three tests. -/
theorem grassmannTable_valid (hpos : 0 < ∑ s, n s) (f : T ⟶ minimalScheme P p q n) :
    (grassmannTable P p q n T f).Valid (n := n) P T.hom :=
  publicTable_valid ((universalPullbackFunctor P p q n hpos T).obj (Discrete.mk f)).of hpos

/-- Two maps into the actual model of §6.6 are equal when their tables agree. -/
theorem grassmannTable_injective (hpos : 0 < ∑ s, n s) :
    Function.Injective (grassmannTable P p q n T) := by
  intro f g h
  let C := ((universalPullbackFunctor P p q n hpos T).obj (Discrete.mk f)).of
  let D := ((universalPullbackFunctor P p q n hpos T).obj (Discrete.mk g)).of
  apply minimalRepresentingMap_eq_of_iso P p q n hpos T f g
  exact systemIsoOfTable C.property.1 D.property.1 C.property.2.2 D.property.2.2 hpos h

/-- Precomposition in the Grassmann model is pullback of each proposed entry. -/
theorem grassmannTable_precomp {T' : Over (Spec (CommRingCat.of k))}
    (f : T ⟶ minimalScheme P p q n) (g : T' ⟶ T) :
    grassmannTable P p q n T' (g ≫ f) = (grassmannTable P p q n T f).pullback g.left := by
  let e := LinearSystem.pullbackCompIso f.left g.left (universalMinimalSystem P p q n)
  exact (e.inv.publicTable_eq _).trans (publicTable_pullback _ _ _)

/-- Theorem 23.10 and §6.6 together. The three tests on the candidate
entries are precisely existence of a unique map to the representing scheme
with the prescribed universal table. -/
theorem valid_iff_unique_grassmann (hpos : 0 < ∑ s, n s)
    (a : HankelTable T.left Op p q (wordBound n)) :
    a.Valid (n := n) P T.hom ↔
      ∃! f : T ⟶ minimalScheme P p q n, grassmannTable P p q n T f = a := by
  constructor
  · intro h
    let C := a.realize hpos h
    let f := minimalClassifyingMap P p q n hpos T C
    have hf : grassmannTable P p q n T f = a :=
      ((minimalClassifyingIso P p q n hpos T C).hom.publicTable_eq _).trans
        (a.publicTable_realize hpos h)
    exact ⟨f, hf, fun g hg => grassmannTable_injective P p q n T hpos (hg.trans hf.symm)⟩
  · rintro ⟨f, rfl, _⟩
    exact grassmannTable_valid P p q n T hpos f

/-- The table of the universal system on the coefficient fiber product is
the universal table of the changed Law presentation, transported by the
actual coefficient-change isomorphism of Theorem 6.12. -/
theorem universalTable_baseChange (hpos : 0 < ∑ s, n s) (c : k →+* k') :
    (publicTable (universalMinimalSystem P p q n) (wordBound n)).pullback
        (minimalBaseChangeProjection P p q n c) =
      (publicTable (universalMinimalSystem (P.mapScalars c) p q n) (wordBound n)).pullback
        (minimalSchemeBaseChangeIso P p q n hpos c).hom.left := by
  rw [← publicTable_pullback, ← publicTable_pullback]
  exact (minimalSchemeBaseChangeUniversalIso P p q n hpos c).hom.publicTable_eq _

/-- Changing all written coefficients preserves precisely the three table
conditions over the new test base. -/
theorem HankelTable.valid_mapScalars_iff (c : k →+* k')
    (b : X ⟶ Spec (CommRingCat.of k')) (a : HankelTable X Op p q (wordBound n)) :
    a.Valid (n := n) (P.mapScalars c) b ↔
      a.Valid (n := n) P (b ≫ Spec.map (CommRingCat.ofHom c)) := by
  constructor
  · intro h
    exact ⟨h.minors, h.shifts, (satisfiesLinearLaws_mapScalars_iff P c b _).mp h.laws⟩
  · intro h
    exact ⟨h.minors, h.shifts, (satisfiesLinearLaws_mapScalars_iff P c b _).mpr h.laws⟩

/-- Under the Part 2 identity-on-systems equivalence for a change of written
coefficients, Theorem 23.9 compares the same two minimal objects. -/
theorem minimalIsoOfTable_mapScalars (hpos : 0 < ∑ s, n s) (c : k →+* k')
    (b : X ⟶ Spec (CommRingCat.of k')) (C D : MinimalRealization (P.mapScalars c) p q n b)
    (h : publicTable C.obj (wordBound n) = publicTable D.obj (wordBound n)) :
    let F := (minimalRealizationMapScalarsEquivalence P p q n c b).functor
    F.mapIso (minimalIsoOfTable C D hpos h) =
      minimalIsoOfTable (F.obj C) (F.obj D) hpos h :=
  minimal_iso_unique _ _ _ _

end

end SHIGURE.MinimalScheme
