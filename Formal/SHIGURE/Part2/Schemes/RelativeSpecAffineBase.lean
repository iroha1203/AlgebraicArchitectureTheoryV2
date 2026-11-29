import Formal.SHIGURE.Part2.Schemes.RelativeSpecSheaves

/-! # Recovering a relative spectrum over an affine coefficient base

The actual top chart recovers the entire relative spectrum. A ring isomorphism
of its sections, together with its coefficient equation, therefore gives an
isomorphism over the coefficient spectrum.
-/

noncomputable section

namespace SHIGURE.SchemeDescent.QuasiCoherentAlgebra

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {k : Type u} [CommRing k]

/-- The whole coefficient spectrum as an object of its affine Zariski site. -/
def coefficientAffine : (Spec (CommRingCat.of k)).AffineZariskiSite :=
  ⟨⊤, isAffineOpen_top _⟩

/-- The top affine chart is the entire relative spectrum over an affine base. -/
def topChartIso (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k))) :
    Spec (C.sections.obj (.op (coefficientAffine (k := k)))) ≅ C.spec := by
  letI : IsIso (coefficientAffine (k := k)).1.ι :=
    inferInstanceAs (IsIso (Spec (CommRingCat.of k)).topIso.hom)
  letI : IsIso (C.chart (coefficientAffine (k := k))) :=
    (C.isPullback_chart (coefficientAffine (k := k))).isIso_snd_of_isIso
  exact asIso (C.chart (coefficientAffine (k := k)))

/-- The recovered top chart retains its original relative-spectrum chart map. -/
theorem topChartIso_hom (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k))) :
    (topChartIso C).hom = C.chart (coefficientAffine (k := k)) := rfl

/-- A coefficient-compatible isomorphism of actual affine sections recovers the
relative spectrum as the spectrum of the indicated coefficient algebra. -/
def affineBaseIso (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k)))
    (A : Type u) [CommRing A] [Algebra k A]
    (e : C.sections.obj (.op (coefficientAffine (k := k))) ≅ CommRingCat.of A)
    (scalar : C.algebra.app (.op (coefficientAffine (k := k))) ≫ e.hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ CommRingCat.ofHom (algebraMap k A)) :
    Over.mk C.projection ≅ specOver (k := k) A := by
  let d : C.spec ≅ Spec (CommRingCat.of A) :=
    (topChartIso C).symm ≪≫ Scheme.Spec.mapIso e.symm.op
  letI : IsIso (C.chart (coefficientAffine (k := k))) :=
    inferInstanceAs (IsIso (topChartIso C).hom)
  refine Over.isoMk d ?_
  apply (cancel_epi (C.chart (coefficientAffine (k := k)))).mp
  change C.chart (coefficientAffine (k := k)) ≫
      ((topChartIso C).inv ≫ Spec.map e.inv) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
  rewrite [← topChartIso_hom C, Category.assoc, Iso.hom_inv_id_assoc]
  rewrite [topChartIso_hom C]
  change _ = C.chart (coefficientAffine (k := k)) ≫ C.projection
  rewrite [C.chart_projection]
  have ringEq : CommRingCat.ofHom (algebraMap k A) ≫ e.inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        C.algebra.app (.op (coefficientAffine (k := k))) := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, scalar,
      Iso.inv_hom_id_assoc]
  rewrite [← Spec.map_comp, ringEq, Spec.map_comp]
  change _ = Spec.map (C.algebra.app (.op (coefficientAffine (k := k)))) ≫
    (isAffineOpen_top (Spec (CommRingCat.of k))).fromSpec
  rewrite [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  rfl

/-- The reconstructed algebra sheaf has exactly the prescribed affine sections. -/
def topSheafSectionsIso (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k))) :
    C.algebraSheaf.right.val.obj (.op ⊤) ≅
      C.sections.obj (.op (coefficientAffine (k := k))) :=
  C.sectionsIsoDirectImage.app (.op (coefficientAffine (k := k)))

/-- The comparison of top sections preserves the actual base action. -/
theorem topSheafSectionsIso_algebra
    (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k))) :
    C.algebraSheaf.hom.val.app (.op ⊤) ≫ (topSheafSectionsIso C).hom =
      C.algebra.app (.op (coefficientAffine (k := k))) := by
  exact NatTrans.congr_app C.sectionsIsoDirectImage_algebra
    (.op (coefficientAffine (k := k)))

/-- A coefficient-compatible isomorphism of the actual algebra sheaf's top
sections gives the relative spectrum over the original coefficient spectrum. -/
def affineBaseIsoOfSheafSections
    (C : QuasiCoherentAlgebra (Spec (CommRingCat.of k)))
    (A : Type u) [CommRing A] [Algebra k A]
    (e : C.algebraSheaf.right.val.obj (.op ⊤) ≅ CommRingCat.of A)
    (scalar : C.algebraSheaf.hom.val.app (.op ⊤) ≫ e.hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ CommRingCat.ofHom (algebraMap k A)) :
    Over.mk C.projection ≅ specOver (k := k) A := by
  refine affineBaseIso C A ((topSheafSectionsIso C).symm ≪≫ e) ?_
  change C.algebra.app (.op (coefficientAffine (k := k))) ≫
    (topSheafSectionsIso C).inv ≫ e.hom = _
  rewrite [← topSheafSectionsIso_algebra C, Category.assoc, Iso.hom_inv_id_assoc]
  exact scalar

end SHIGURE.SchemeDescent.QuasiCoherentAlgebra
