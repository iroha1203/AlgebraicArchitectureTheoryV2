import Formal.SHIGURE.Part2.Schemes.ResidualAlgebraAffineImageQuotients
import Formal.SHIGURE.Part2.Schemes.AffineModuleEpimorphisms

/-! # Original ideal quotients in actual affine algebra coordinates

An actual algebra is identified with its affine coefficient algebra. The
full source maps epimorphically onto the original ideal module, and its
inclusion square determines the quotient and its projection coordinates.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.ResidualAlgebraAffineChartQuotients

open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open AffineAlgebraIdeals SHIGURE.StackQuantities

universe u

/-- Global-section functor used to transport the ambient quotient comparison to
coefficient rings; it evaluates the underlying algebra sheaf on the top open. -/
private def globalAlgebraSections (X : Scheme.{u}) : Under X.sheaf ⥤ CommRingCat.{u} :=
  Under.forget X.sheaf ⋙ sheafToPresheaf _ CommRingCat ⋙
    (evaluation X.Opensᵒᵖ CommRingCat).obj (op ⊤)

variable (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A]
  (I : Ideal A) (E : (Spec R).Modules) (q : E ⟶ idealModule R A I)
  (C : Under (Spec R).sheaf) (e : C ≅ algebraSheaf R A)
  (i : E ⟶ algebraUnderlyingModule C)
  (square : i ≫ (algebraUnderlyingFunctor (Spec R)).map e.hom = q ≫ idealInclusion R A I)

include square

/-- Changing the ambient algebra coordinates preserves the actual full-source quotient. -/
def ambientQuotientIso :
    ResidualAlgebra.quotient E C i ≅
      ResidualAlgebra.quotient E (algebraSheaf R A) (q ≫ idealInclusion R A I) :=
  ResidualAlgebra.mapIso E C i (q ≫ idealInclusion R A I) (Iso.refl E) e
    (by simpa only [Iso.refl_hom, Category.id_comp] using square)

/-- The actual quotient, in its original affine ideal coordinates. -/
def quotientIso [Epi q] (qc : IsQuasiCoherentModule E) :
    ResidualAlgebra.quotient E C i ≅ quotientSheaf R A I :=
  ambientQuotientIso R A I E q C e i square ≪≫
    ResidualAlgebraAffineImageQuotients.quotientIso R A I E q qc

/-- The quotient comparison preserves the original projection. -/
theorem quotientIso_projection [Epi q] (qc : IsQuasiCoherentModule E) :
    ResidualAlgebra.quotientπ E C i ≫ (quotientIso R A I E q C e i square qc).hom =
      e.hom ≫ quotientMap R A I := by
  change ResidualAlgebra.quotientπ E C i ≫
    ((ambientQuotientIso R A I E q C e i square).hom ≫ _) = _
  rw [← Category.assoc]
  change (ResidualAlgebra.quotientπ E C i ≫ ResidualAlgebra.map E C i
    (q ≫ idealInclusion R A I) (𝟙 E) e.hom
      (by simpa only [Category.id_comp] using square)) ≫ _ = _
  rw [ResidualAlgebra.quotientπ_map, Category.assoc,
    ResidualAlgebraAffineImageQuotients.quotientIso_projection]

/-- The actual global quotient sections are the original coefficient quotient. -/
def quotientSectionsIso [Epi q] (qc : IsQuasiCoherentModule E) :
    (ResidualAlgebra.quotient E C i).right.val.obj (op ⊤) ≅ CommRingCat.of (A ⧸ I) :=
  (globalAlgebraSections (Spec R)).mapIso (ambientQuotientIso R A I E q C e i square) ≪≫
    ResidualAlgebraAffineImageQuotients.quotientSectionsIso R A I E q qc

/-- Projection coordinates are transported through the actual ambient algebra isomorphism. -/
theorem quotientSectionsIso_projection [Epi q] (qc : IsQuasiCoherentModule E) :
    (ResidualAlgebra.quotientπ E C i).right.val.app (op ⊤) ≫
        (quotientSectionsIso R A I E q C e i square qc).hom =
      e.hom.right.val.app (op ⊤) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        CommRingCat.ofHom (Ideal.Quotient.mk I) := by
  change (globalAlgebraSections (Spec R)).map (ResidualAlgebra.quotientπ E C i) ≫
    ((globalAlgebraSections (Spec R)).map (ambientQuotientIso R A I E q C e i square).hom ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp]
  have h := ResidualAlgebra.quotientπ_map E C i (q ≫ idealInclusion R A I)
    (𝟙 E) e.hom (by simpa only [Category.id_comp] using square)
  change ResidualAlgebra.quotientπ E C i ≫
      (ambientQuotientIso R A I E q C e i square).hom = _ at h
  rw [h, Functor.map_comp, Category.assoc]
  change e.hom.right.val.app (op ⊤) ≫
    (ResidualAlgebra.quotientπ E (algebraSheaf R A) (q ≫ idealInclusion R A I)).right.val.app (op ⊤) ≫
      (ResidualAlgebraAffineImageQuotients.quotientSectionsIso R A I E q qc).hom = _
  rw [ResidualAlgebraAffineImageQuotients.quotientSectionsIso_projection]

/-- A coefficient is killed by the actual projection precisely when it belongs to the original ideal. -/
theorem projection_eq_zero_iff [Epi q] (qc : IsQuasiCoherentModule E)
    (x : C.right.val.obj (op ⊤)) :
    (ResidualAlgebra.quotientπ E C i).right.val.app (op ⊤) x = 0 ↔
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (e.hom.right.val.app (op ⊤) x) ∈ I := by
  let z := quotientSectionsIso R A I E q C e i square qc
  have h := congrArg (fun f => f x)
    (quotientSectionsIso_projection R A I E q C e i square qc)
  change z.hom ((ResidualAlgebra.quotientπ E C i).right.val.app (op ⊤) x) =
    Ideal.Quotient.mk I ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (e.hom.right.val.app (op ⊤) x)) at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h]
  exact ⟨fun hz => by rw [hz, map_zero], fun hz =>
    z.commRingCatIsoToRingEquiv.injective (by simpa only [map_zero] using hz)⟩

/-- The kernel ideal is the pullback of the original chart ideal through the actual coordinates. -/
theorem projection_kernel [Epi q] (qc : IsQuasiCoherentModule E) :
    RingHom.ker ((ResidualAlgebra.quotientπ E C i).right.val.app (op ⊤)).hom =
      I.comap (((Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom.comp
        (e.hom.right.val.app (op ⊤)).hom) := by
  ext x
  exact projection_eq_zero_iff R A I E q C e i square qc x

omit square in
/-- Affine sections of a full source epimorphism have exactly the image
specified by the original ideal and its actual inclusion coordinates. -/
theorem affine_source_range {X : Scheme.{u}} {M N : X.Modules}
    (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    (p : M ⟶ N) [Epi p] (D : Under X.sheaf)
    (j : N ⟶ algebraUnderlyingModule D) (U : X.affineOpens)
    (B : Type u) [CommRing B] (J : Ideal B)
    (ambient : B ≃+* D.right.val.obj (op U.1))
    (source : J ≃ N.val.obj (op U.1))
    (coordinates : ∀ a : J, j.val.app (op U.1) (source a) = ambient a)
    (z : D.right.val.obj (op U.1)) :
    (∃ y, (p ≫ j).val.app (op U.1) y = z) ↔ ambient.symm z ∈ J := by
  constructor
  · rintro ⟨y, hy⟩
    let a : J := source.symm (p.val.app (op U.1) y)
    have ha : ambient a = z := by
      rw [← coordinates a]
      change j.val.app (op U.1) (source (source.symm (p.val.app (op U.1) y))) = z
      rw [Equiv.apply_symm_apply]
      exact hy
    have he : ambient.symm z = a := by rw [← ha, ambient.symm_apply_apply]
    rw [he]
    exact a.property
  · intro hz
    let a : J := ⟨ambient.symm z, hz⟩
    obtain ⟨y, hy⟩ := affineSections_surjective_of_epi p qcM qcN U (source a)
    refine ⟨y, ?_⟩
    change j.val.app (op U.1) (p.val.app (op U.1) y) = z
    rw [hy, coordinates a]
    exact ambient.apply_symm_apply z

end SHIGURE.SchemeDescent.ResidualAlgebraAffineChartQuotients
