import Formal.SHIGURE.Part2.Families.StructuredDescent
import Formal.SHIGURE.Part2.Schemes.OpenCoverDescentEquivalence
import Mathlib.CategoryTheory.Whiskering

/-! # Structured Zariski descent and compatible sections

This is the compatible-sections comparison in Lemma B.6 and Lemma 6.2.
The carrier of the canonical realization-descent inverse agrees naturally
with the existing module of compatible sections. Its image under the
quasi-coherent comparison is specified by the actual two counits and the
strong carrier comparison, so the identification respects restriction.

## Implementation notes

The lift through a fully faithful comparison is first constructed in
abstract categories. The concrete construction then uses the actual
`openCoverCompatibleSectionsInverse` and its counit. No global realization
is supplied as input, and no comparison conclusion is assumed as a field.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open CategoryTheory

section InverseComparison

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  (E : A ≌ B) (K : A ⥤ C) (H : B ⥤ D) (J : C ⥤ D)
  (a : E.functor ⋙ H ≅ K ⋙ J) (V : D ⥤ C) (e : V ⋙ J ≅ 𝟭 D)

/-- The comparison of two inverse constructions, before lifting through `J`.
Its factors are exactly the strong comparison and the two actual counits. -/
def inverseComparisonImageIso : (E.inverse ⋙ K) ⋙ J ≅ (H ⋙ V) ⋙ J :=
  Functor.associator E.inverse K J ≪≫
    Functor.isoWhiskerLeft E.inverse a.symm ≪≫
    (Functor.associator E.inverse E.functor H).symm ≪≫
    Functor.isoWhiskerRight E.counitIso H ≪≫ Functor.leftUnitor H ≪≫
    (Functor.rightUnitor H).symm ≪≫ Functor.isoWhiskerLeft H e.symm ≪≫
    (Functor.associator H V J).symm

/-- The image comparison has the prescribed component, including both counits. -/
theorem inverseComparisonImageIso_hom_app (b : B) :
    (inverseComparisonImageIso E K H J a V e).hom.app b =
      a.inv.app (E.inverse.obj b) ≫ H.map (E.counitIso.hom.app b) ≫
        e.inv.app (H.obj b) := by
  simp [inverseComparisonImageIso]

/-- Full faithfulness lifts the comparison to a natural isomorphism of global objects. -/
def inverseComparisonIso (hJ : J.FullyFaithful) : E.inverse ⋙ K ≅ H ⋙ V :=
  (hJ.whiskeringRight B).preimageIso (inverseComparisonImageIso E K H J a V e)

/-- Whiskering the lifted identification gives the prescribed comparison exactly. -/
theorem inverseComparisonIso_map_hom (hJ : J.FullyFaithful) :
    ((Functor.whiskeringRight B C D).obj J).map
        (inverseComparisonIso E K H J a V e hJ).hom =
      (inverseComparisonImageIso E K H J a V e).hom := by
  exact (hJ.whiskeringRight B).map_preimage _

/-- Mapping the lifted identification gives exactly the specified counit formula. -/
theorem inverseComparisonIso_map_hom_app (hJ : J.FullyFaithful) (b : B) :
    J.map ((inverseComparisonIso E K H J a V e hJ).hom.app b) =
      a.inv.app (E.inverse.obj b) ≫ H.map (E.counitIso.hom.app b) ≫
        e.inv.app (H.obj b) := by
  change J.map (hJ.preimage ((inverseComparisonImageIso E K H J a V e).hom.app b)) = _
  rw [hJ.map_preimage, inverseComparisonImageIso_hom_app]

/-- Restriction followed by the compatible-sections counit equals the original descent counit. -/
theorem inverseComparisonIso_counit (hJ : J.FullyFaithful) (b : B) :
    J.map ((inverseComparisonIso E K H J a V e hJ).hom.app b) ≫ e.hom.app (H.obj b) =
      a.inv.app (E.inverse.obj b) ≫ H.map (E.counitIso.hom.app b) := by
  rw [inverseComparisonIso_map_hom_app]
  simp [Category.assoc]

end InverseComparison

end SHIGURE.SchemeDescent

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
open SHIGURE.SchemeDescent

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
  {X : Scheme.{u}} (cover : Scheme.OpenCover.{u} X)

/-- The canonical comparison equivalence for actual structured descent on this open cover. -/
def zariskiRealizationComparisonEquivalence :
    allSchemeRealizations P rank X ≌
      (schemeRealizationsPseudofunctor P rank).DescentData cover.f := by
  letI := zariskiRealizationComparison_isEquivalence P rank cover
  exact ((schemeRealizationsPseudofunctor P rank).toDescentData cover.f).asEquivalence

/-- Descend the actual structured datum canonically, then take its carrier at `s`. -/
def zariskiRealizationInverseCarrier (s : sig.SortType) :
    (schemeRealizationsPseudofunctor P rank).DescentData cover.f ⥤
      quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  (zariskiRealizationComparisonEquivalence P rank cover).inverse ⋙
    allSchemeCarrierFunctor P rank X s

/-- Apply the strong carrier transformation, then glue by the existing module of compatible sections. -/
def zariskiCompatibleSectionsCarrier (s : sig.SortType) :
    (schemeRealizationsPseudofunctor P rank).DescentData cover.f ⥤
      quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f ⋙
    openCoverCompatibleSectionsInverse cover

/-- The actual compatible-sections construction naturally identifies with the
carrier of the canonical structured inverse, for every original descent datum. -/
def zariskiCarrierCompatibleSectionsIso (s : sig.SortType) :
    zariskiRealizationInverseCarrier P rank cover s ≅
      zariskiCompatibleSectionsCarrier P rank cover s := by
  letI := openCoverComparison_isEquivalence cover
  exact inverseComparisonIso
    (zariskiRealizationComparisonEquivalence P rank cover)
    (allSchemeCarrierFunctor P rank X s)
    (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f)
    (quasiCoherentModulesPseudofunctor.toDescentData cover.f)
    (strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f)
    (openCoverCompatibleSectionsInverse cover) (openCoverCompatibleSectionsCounit cover)
    (Functor.FullyFaithful.ofFullyFaithful _)

/-- The comparison in descent data has exactly the canonical strong
comparison and the two counits as its defining factors. -/
def zariskiCarrierComparisonImageIso (s : sig.SortType) :
    zariskiRealizationInverseCarrier P rank cover s ⋙
        quasiCoherentModulesPseudofunctor.toDescentData cover.f ≅
      zariskiCompatibleSectionsCarrier P rank cover s ⋙
        quasiCoherentModulesPseudofunctor.toDescentData cover.f :=
  inverseComparisonImageIso
    (zariskiRealizationComparisonEquivalence P rank cover)
    (allSchemeCarrierFunctor P rank X s)
    (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f)
    (quasiCoherentModulesPseudofunctor.toDescentData cover.f)
    (strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f)
    (openCoverCompatibleSectionsInverse cover) (openCoverCompatibleSectionsCounit cover)

/-- On a datum, the comparison component is the strong carrier comparison,
then the structured counit, then the inverse compatible-sections counit. -/
theorem zariskiCarrierComparisonImageIso_hom_app (s : sig.SortType)
    (D : (schemeRealizationsPseudofunctor P rank).DescentData cover.f) :
    (zariskiCarrierComparisonImageIso P rank cover s).hom.app D =
    (strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f).inv.app
        ((zariskiRealizationComparisonEquivalence P rank cover).inverse.obj D) ≫
      (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).map
        ((zariskiRealizationComparisonEquivalence P rank cover).counitIso.hom.app D) ≫
      (openCoverCompatibleSectionsCounit cover).inv.app
        ((strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj D) := by
  exact inverseComparisonImageIso_hom_app _ _ _ _ _ _ _ D

/-- The QC-comparison image of the carrier identification is precisely the
canonical counit comparison, as a natural transformation on all descent data. -/
theorem zariskiCarrierCompatibleSectionsIso_map_hom (s : sig.SortType) :
    ((Functor.whiskeringRight _ _ _).obj
      (quasiCoherentModulesPseudofunctor.toDescentData cover.f)).map
        (zariskiCarrierCompatibleSectionsIso P rank cover s).hom =
      (zariskiCarrierComparisonImageIso P rank cover s).hom := by
  exact inverseComparisonIso_map_hom _ _ _ _ _ _ _ _

/-- On every datum, restricting the carrier identification gives exactly
the component of the canonical counit comparison. -/
theorem zariskiCarrierCompatibleSectionsIso_map_hom_app (s : sig.SortType)
    (D : (schemeRealizationsPseudofunctor P rank).DescentData cover.f) :
    (((Functor.whiskeringRight _ _ _).obj
      (quasiCoherentModulesPseudofunctor.toDescentData cover.f)).map
        (zariskiCarrierCompatibleSectionsIso P rank cover s).hom).app D =
      (zariskiCarrierComparisonImageIso P rank cover s).hom.app D :=
  congrArg (fun n => n.app D) (zariskiCarrierCompatibleSectionsIso_map_hom P rank cover s)

/-- The QC comparison image at each datum is exactly the original three
canonical factors, with the actual compatible-sections counit. -/
theorem zariskiCarrierCompatibleSectionsIso_map_hom_app_eq_counits (s : sig.SortType)
    (D : (schemeRealizationsPseudofunctor P rank).DescentData cover.f) :
    (((Functor.whiskeringRight _ _ _).obj
      (quasiCoherentModulesPseudofunctor.toDescentData cover.f)).map
        (zariskiCarrierCompatibleSectionsIso P rank cover s).hom).app D =
    (strongTransToDescentDataIso (schemeCarrierStrongTrans P rank s) cover.f).inv.app
        ((zariskiRealizationComparisonEquivalence P rank cover).inverse.obj D) ≫
      (strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).map
        ((zariskiRealizationComparisonEquivalence P rank cover).counitIso.hom.app D) ≫
      (openCoverCompatibleSectionsCounit cover).inv.app
        ((strongTransDescentFunctor (schemeCarrierStrongTrans P rank s) cover.f).obj D) :=
  (zariskiCarrierCompatibleSectionsIso_map_hom_app P rank cover s D).trans
    (zariskiCarrierComparisonImageIso_hom_app P rank cover s D)

/-- The identification agrees on each covering component with the original
structured restriction and the actual compatible-sections counit. -/
theorem zariskiCarrierCompatibleSectionsIso_restrict (s : sig.SortType)
    (D : (schemeRealizationsPseudofunctor P rank).DescentData cover.f) (i : cover.I₀) :
    ((((Functor.whiskeringRight _ _ _).obj
      (quasiCoherentModulesPseudofunctor.toDescentData cover.f)).map
        (zariskiCarrierCompatibleSectionsIso P rank cover s).hom).app D).hom i =
      ((zariskiCarrierComparisonImageIso P rank cover s).hom.app D).hom i :=
  congrArg (fun m => m.hom i)
    (zariskiCarrierCompatibleSectionsIso_map_hom_app P rank cover s D)

/-- On an original chart, the actual QC pullback of the global identification
is the corresponding component of the canonical counit comparison. -/
theorem zariskiCarrierCompatibleSectionsIso_pullback (s : sig.SortType)
    (D : (schemeRealizationsPseudofunctor P rank).DescentData cover.f) (i : cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.map
      (X := (zariskiRealizationInverseCarrier P rank cover s).obj D)
      (Y := (zariskiCompatibleSectionsCarrier P rank cover s).obj D)
      ((zariskiCarrierCompatibleSectionsIso P rank cover s).hom.app D) =
      ((zariskiCarrierComparisonImageIso P rank cover s).hom.app D).hom i := by
  exact zariskiCarrierCompatibleSectionsIso_restrict P rank cover s D i

end SHIGURE.RealizationFamilies
