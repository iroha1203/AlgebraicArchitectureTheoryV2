import Formal.SHIGURE.Part2.Schemes.ResidualAlgebraAffineSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalChartImages
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLawAlgebra
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualProjectionIdeals

/-! # The original Law quotient on a valid splitting chart

The actual original full source maps epimorphically to its constructed
chart ideal module. Its affine coordinates determine the actual Law
projection and quotient. All chart maps are generated from the original
primitive and Law data.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualOriginalAffineQuotients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceSources ResidualScalarEvaluation ResidualOnStack ResidualCharts
universe u

/-- Section functor used to transport algebra-sheaf comparisons to an open;
it evaluates the underlying algebra sheaf without changing its section ring. -/
private def algebraSections (X : Scheme.{u}) (U : X.Opens) : Under X.sheaf ⥤ CommRingCat.{u} :=
  Under.forget X.sheaf ⋙ sheafToPresheaf _ CommRingCat ⋙
    (evaluation X.Opensᵒᵖ CommRingCat).obj (op U)

/-- An actual algebra-sheaf isomorphism preserves the native structure-ring action on every open. -/
def algebraSectionsAlgEquiv {X : Scheme.{u}} {C D : Under X.sheaf} (e : C ≅ D)
    (U : X.Opens) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    C.right.val.obj (op U) ≃ₐ[Γ(X, U)] D.right.val.obj (op U) := by
  letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
  refine { ((algebraSections X U).mapIso e).commRingCatIsoToRingEquiv with
    commutes' := fun r => ?_ }
  exact congrArg (fun k : X.sheaf ⟶ D.right => k.val.app (op U) r) (Under.w e.hom)

/-- The section-algebra comparison reads the actual forward algebra-sheaf map. -/
theorem algebraSectionsAlgEquiv_apply {X : Scheme.{u}} {C D : Under X.sheaf} (e : C ≅ D)
    (U : X.Opens) (x : C.right.val.obj (op U)) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    algebraSectionsAlgEquiv e U x = e.hom.right.val.app (op U) x := rfl

/-- The inverse comparison reads the actual inverse algebra-sheaf map. -/
theorem algebraSectionsAlgEquiv_symm_apply {X : Scheme.{u}} {C D : Under X.sheaf} (e : C ≅ D)
    (U : X.Opens) (x : D.right.val.obj (op U)) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    (algebraSectionsAlgEquiv e U).symm x = e.inv.right.val.app (op U) x := rfl

/-- Coordinate transport for `sourceCoordinates`, restricting a ring
equivalence to an ideal and its mapped ideal. -/
private def mappedIdealEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) : I ≃ I.map e.toRingHom where
  toFun x := ⟨e x, Ideal.mem_map_of_mem _ x.property⟩
  invFun y := ⟨e.symm y, Ideal.symm_apply_mem_of_equiv_iff.mpr y.property⟩
  left_inv x := by apply Subtype.ext; exact e.symm_apply_apply x
  right_inv y := by apply Subtype.ext; exact e.apply_symm_apply y

/-- Inverse-coordinate API for `mappedIdealEquiv`, recovering the underlying
element of the mapped ideal after transport back and forth. -/
private theorem mappedIdealEquiv_symm_coe {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (y : I.map e.toRingHom) :
    e ((mappedIdealEquiv e I).symm y).val = y.val :=
  congrArg Subtype.val ((mappedIdealEquiv e I).apply_symm_apply y)

/-- Ideal-section coordinates used by `chartSourceCoordinates`, obtained
by composing the inverse mapped-ideal equivalence with the supplied source coordinates. -/
private def sourceCoordinates {X : Scheme.{u}} (C : Under X.sheaf) (N : X.Modules)
    (U : X.affineOpens) {A : Type u} [CommRing A]
    (I : Ideal A) (e : A ≃+* C.right.val.obj (op U.1))
    (a : I ≃ N.val.obj (op U.1)) : (I.map e.toRingHom) ≃ N.val.obj (op U.1) :=
  (mappedIdealEquiv e I).symm.trans a

/-- Inclusion API for `sourceCoordinates`: the supplied coordinate square
identifies the transported source inclusion with the mapped ideal inclusion. -/
private theorem sourceCoordinates_inclusion {X : Scheme.{u}}
    (C : Under X.sheaf) (N : X.Modules) (j : N ⟶ algebraUnderlyingModule C)
    (U : X.affineOpens) {A : Type u} [CommRing A]
    (I : Ideal A) (e : A ≃+* C.right.val.obj (op U.1))
    (a : I ≃ N.val.obj (op U.1))
    (coordinates : ∀ x : I, j.val.app (op U.1) (a x) = e x)
    (y : I.map e.toRingHom) :
    j.val.app (op U.1) (sourceCoordinates C N U I e a y) = y.val := by
  exact (coordinates ((mappedIdealEquiv e I).symm y)).trans (mappedIdealEquiv_symm_coe e I y)

/-- Transport comparison for `recoveredSectionsIso`, induced by equality of
the two module maps defining the residual quotient. -/
private def quotientIsoOfEq {X : Scheme.{u}} (E : X.Modules) (C : Under X.sheaf)
    (i j : E ⟶ algebraUnderlyingModule C) (h : i = j) :
    ResidualAlgebra.quotient E C i ≅ ResidualAlgebra.quotient E C j :=
  eqToIso (congrArg (ResidualAlgebra.quotient E C) h)

/-- Projection API for `quotientIsoOfEq`, preserving the residual quotient
projection under the supplied equality of defining module maps. -/
private theorem quotientIsoOfEq_projection {X : Scheme.{u}} (E : X.Modules) (C : Under X.sheaf)
    (i j : E ⟶ algebraUnderlyingModule C) (h : i = j) :
    ResidualAlgebra.quotientπ E C i ≫ (quotientIsoOfEq E C i j h).hom =
      ResidualAlgebra.quotientπ E C j := by
  subst j
  exact Category.comp_id _

/-- Cancellation API for `recoveredSectionsIso_projection`: a functor sends
the recovery comparison and its inverse to mutually inverse maps. -/
private theorem map_recovery_readout {K L : Type*} [Category K] [Category L]
    (F : K ⥤ L) {C D Q : K} {H : L} (p : C ⟶ Q) (e : D ≅ Q) (z : F.obj Q ⟶ H) :
    F.map (p ≫ e.inv) ≫ F.map e.hom ≫ z = F.map p ≫ z := by
  have h : F.map e.inv ≫ F.map e.hom = 𝟙 _ := by
    rw [← F.map_comp, e.inv_hom_id, F.map_id]
  rw [F.map_comp]
  calc
    (F.map p ≫ F.map e.inv) ≫ F.map e.hom ≫ z =
        F.map p ≫ (F.map e.inv ≫ F.map e.hom) ≫ z := by simp only [Category.assoc]
    _ = F.map p ≫ z := by rw [h, Category.id_comp]

section Recovery
variable {X : Scheme.{u}} (E : X.Modules) (qcE : IsQuasiCoherentModule E)
  (C : Under X.sheaf) (qcC : IsQuasiCoherentSheafAlgebra C)
  (N : X.Modules) (qcN : IsQuasiCoherentModule N) (q : E ⟶ N) [Epi q]
  (j : N ⟶ algebraUnderlyingModule C) (U : X.affineOpens)
  (J : Ideal (C.right.val.obj (op U.1))) (a : J ≃ N.val.obj (op U.1))
  (coordinates : ∀ y : J, j.val.app (op U.1) (a y) = y.val)
  (i : E ⟶ algebraUnderlyingModule C) (factor : i = q ≫ j)
  (D : Under X.sheaf) (recovery : D ≅ ResidualAlgebra.quotient E C i)

/-- Affine quotient coordinates for a recovered algebra, using the supplied
recovery isomorphism, source factorization, quasi-coherence, and ideal coordinates. -/
private def recoveredSectionsIso : D.right.val.obj (op U.1) ≅
    CommRingCat.of (C.right.val.obj (op U.1) ⧸ J) :=
  (algebraSections X U.1).mapIso recovery ≪≫
    (algebraSections X U.1).mapIso (quotientIsoOfEq E C i (q ≫ j) factor) ≪≫
      ResidualAlgebraAffineSections.sectionsIso E qcE C qcC N qcN q j U J a coordinates

/-- Projection API for `recoveredSectionsIso`, combining recovery
cancellation with the affine ideal-quotient projection formula. -/
private theorem recoveredSectionsIso_projection :
    (ResidualAlgebra.quotientπ E C i ≫ recovery.inv).right.val.app (op U.1) ≫
      (recoveredSectionsIso E qcE C qcC N qcN q j U J a coordinates i factor D recovery).hom =
        CommRingCat.ofHom (Ideal.Quotient.mk J) := by
  subst i
  let S := algebraSections X U.1
  let z := ResidualAlgebraAffineSections.sectionsIso E qcE C qcC N qcN q j U J a coordinates
  change S.map (ResidualAlgebra.quotientπ E C (q ≫ j) ≫ recovery.inv) ≫
    (S.map recovery.hom ≫ z.hom) = _
  exact (map_recovery_readout S (ResidualAlgebra.quotientπ E C (q ≫ j)) recovery z.hom).trans
    (ResidualAlgebraAffineSections.sectionsIso_projection E qcE C qcC N qcN q j U J a coordinates)
end Recovery

/-- Kernel API for `originalLawImageIdeal_eq_chartImageIdeal`: the supplied
quotient projection formula identifies the kernel with `J` through the ring isomorphism. -/
private theorem kernel_of_projection_readout {A D : CommRingCat.{u}}
    (p : A ⟶ D) (J : Ideal A) (z : D ≅ CommRingCat.of (A ⧸ J))
    (h : p ≫ z.hom = CommRingCat.ofHom (Ideal.Quotient.mk J)) : RingHom.ker p.hom = J := by
  ext a
  have ha := congrArg (fun k => k a) h
  change z.hom (p a) = Ideal.Quotient.mk J a at ha
  change p a = 0 ↔ a ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← ha]
  exact ⟨fun hz => by rw [hz, map_zero], fun hz =>
    z.commRingCatIsoToRingEquiv.injective (by simpa only [map_zero] using hz)⟩

/-- Algebra comparison used by `chartLawSectionsAlgEquiv`; compatibility of
the supplied projection with the quotient map determines the structure-ring action. -/
private def quotientAlgEquivOfReadout {X : Scheme.{u}} (C D : Under X.sheaf) (U : X.Opens)
    (p : C ⟶ D) (J : Ideal (C.right.val.obj (op U)))
    (z : D.right.val.obj (op U) ≅ CommRingCat.of (C.right.val.obj (op U) ⧸ J))
    (h : p.right.val.app (op U) ≫ z.hom = CommRingCat.ofHom (Ideal.Quotient.mk J)) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    D.right.val.obj (op U) ≃ₐ[Γ(X, U)] (C.right.val.obj (op U) ⧸ J) := by
  letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
  refine { z.commRingCatIsoToRingEquiv with commutes' := fun r => ?_ }
  have hr := congrArg (fun k => k (C.hom.val.app (op U) r)) h
  have hw := congrArg (fun k : X.sheaf ⟶ D.right => k.val.app (op U) r) (Under.w p)
  change p.right.val.app (op U) (C.hom.val.app (op U) r) = D.hom.val.app (op U) r at hw
  change z.hom (p.right.val.app (op U) (C.hom.val.app (op U) r)) =
    Ideal.Quotient.mk J (C.hom.val.app (op U) r) at hr
  rw [hw] at hr
  exact hr

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original symmetric coefficient algebra is the actual ambient algebra on an affine open. -/
def chartAmbientAlgEquiv (T : CoGrothendieck F) (U : T.base.affineOpens) :
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) :=
      (C.hom.val.app (op U.1)).hom.toAlgebra
    SymmetricAlgebra Γ(T.base, U.1) (((P.quantitySheaf valid atlas hA).module T).val.obj (op U.1)) ≃ₐ[Γ(T.base, U.1)]
      C.right.val.obj (op U.1) := by
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  let Q := (P.quantitySheaf valid atlas hA).module T
  letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) :=
    (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T.base, U.1) ((SymmetricAlgebraSheaf.algebra Q).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra Q).hom.val.app (op U.1)).hom.toAlgebra
  exact (SymmetricAlgebraSheaf.affineSectionIso Q
    (P.quantitySheaf_quasiCoherent valid atlas hA T) U).trans
      (algebraSectionsAlgEquiv (quantityAmbientIso P valid atlas hA T) U.1).symm

/-- The same ambient comparison as an ordinary ring equivalence. -/
def chartAmbientRingEquiv (T : CoGrothendieck F) (U : T.base.affineOpens) :
    AffineSymmetricAlgebra P valid atlas hA T U ≃+*
      ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U.1) := by
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) :=
    (C.hom.val.app (op U.1)).hom.toAlgebra
  exact (chartAmbientAlgEquiv P valid atlas hA T U).toRingEquiv

/-- The original chart ideal in the actual reconstructed ambient coordinates. -/
def chartImageIdeal (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    Ideal (((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U.1)) :=
  (atlasPieceIdeal P valid atlas hA T c d U).map (chartAmbientRingEquiv P valid atlas hA T U).toRingHom

/-- Source coordinates for `chartLawSectionsIso`, transporting the original
chart ideal to the reconstructed ambient ring and retaining its source section comparison. -/
private def chartSourceCoordinates (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    chartImageIdeal P valid atlas hA T c d U ≃
      (chartSource P valid atlas hA T c d).val.obj (op U.1) :=
  sourceCoordinates _ _ U (atlasPieceIdeal P valid atlas hA T c d U)
    (chartAmbientRingEquiv P valid atlas hA T U)
    (chartSourceAffineEquiv P valid atlas hA T c d U).toEquiv

/-- Inclusion API for `chartSourceCoordinates_inclusion`, transporting the
original chart inclusion formula through the reconstructed ambient comparison. -/
private theorem chartInclusion_coordinates (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (a : atlasPieceIdeal P valid atlas hA T c d U) :
    (chartInclusionToAmbient P valid atlas hA T c d).val.app (op U.1)
      (chartSourceAffineEquiv P valid atlas hA T c d U a) =
        chartAmbientRingEquiv P valid atlas hA T U a := by
  change (residualAmbientIso P valid atlas hA T).inv.val.app (op U.1)
    ((chartInclusion P valid atlas hA T c d).val.app (op U.1)
      (chartSourceAffineEquiv P valid atlas hA T c d U a)) = _
  rw [chartSourceAffineEquiv_inclusion]
  rfl

/-- Inclusion API used by `chartLawSectionsIso`: the transported chart source
coordinates identify the actual source inclusion with the chart image ideal inclusion. -/
private theorem chartSourceCoordinates_inclusion (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (a : chartImageIdeal P valid atlas hA T c d U) :
    (chartInclusionToAmbient P valid atlas hA T c d).val.app (op U.1)
      (chartSourceCoordinates P valid atlas hA T c d U a) = a.val :=
  sourceCoordinates_inclusion _ _ (chartInclusionToAmbient P valid atlas hA T c d) U
    (atlasPieceIdeal P valid atlas hA T c d U) (chartAmbientRingEquiv P valid atlas hA T U)
    (chartSourceAffineEquiv P valid atlas hA T c d U).toEquiv
    (chartInclusion_coordinates P valid atlas hA T c d U) a

/-- On each valid chart, the actual Law algebra sections are the original chart image quotient. -/
def chartLawSectionsIso (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (U : T.base.affineOpens) :
    ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U.1) ≅
      CommRingCat.of ((((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U.1)) ⧸
        chartImageIdeal P valid atlas hA T c d U) := by
  let E := (originalResidualModule P valid atlas hA).module T
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  let q := originalResidualChartMap P valid atlas hA T c d hc hd
  let j := chartInclusionToAmbient P valid atlas hA T c d
  haveI : Epi q := originalResidualChartMap_epi P valid atlas hA T c d hc hd
  let h : originalResidualInclusion P valid atlas hA T = q ≫ j :=
    (originalResidualChartMap_inclusion P valid atlas hA T c d hc hd).symm
  exact recoveredSectionsIso E
    ((originalResidualModule_properties P valid atlas hA).1 T) C
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf_quasiCoherent
    (chartSource P valid atlas hA T c d) (chartSource_quasiCoherent P valid atlas hA T c d)
    q j U (chartImageIdeal P valid atlas hA T c d U)
    (chartSourceCoordinates P valid atlas hA T c d U)
    (chartSourceCoordinates_inclusion P valid atlas hA T c d U)
    (originalResidualInclusion P valid atlas hA T) h _
    ((originalResidualSourceData P valid atlas hA).sheafIso T)

/-- The actual original Law projection reads the original chart ideal quotient map. -/
theorem chartLawSectionsIso_projection (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (U : T.base.affineOpens) :
    (originalLawProjection P valid atlas hA T).right.val.app (op U.1) ≫
      (chartLawSectionsIso P valid atlas hA T c d hc hd U).hom =
        CommRingCat.ofHom (Ideal.Quotient.mk (chartImageIdeal P valid atlas hA T c d U)) := by
  let q := originalResidualChartMap P valid atlas hA T c d hc hd
  haveI : Epi q := originalResidualChartMap_epi P valid atlas hA T c d hc hd
  exact recoveredSectionsIso_projection
    ((originalResidualModule P valid atlas hA).module T)
    ((originalResidualModule_properties P valid atlas hA).1 T)
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf_quasiCoherent
    (chartSource P valid atlas hA T c d) (chartSource_quasiCoherent P valid atlas hA T c d)
    q (chartInclusionToAmbient P valid atlas hA T c d) U (chartImageIdeal P valid atlas hA T c d U)
    (chartSourceCoordinates P valid atlas hA T c d U)
    (chartSourceCoordinates_inclusion P valid atlas hA T c d U)
    (originalResidualInclusion P valid atlas hA T)
    (originalResidualChartMap_inclusion P valid atlas hA T c d hc hd).symm _
    ((originalResidualSourceData P valid atlas hA).sheafIso T)


/-- On each valid chart, the actual Law projection kernel is the original chart ideal image. -/
theorem originalLawImageIdeal_eq_chartImageIdeal (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) (U : T.base.affineOpens) :
    ResidualProjectionIdeals.originalLawImageIdeal P valid atlas hA T U.1 =
      chartImageIdeal P valid atlas hA T c d U :=
  kernel_of_projection_readout ((originalLawProjection P valid atlas hA T).right.val.app (op U.1))
    (chartImageIdeal P valid atlas hA T c d U)
    (chartLawSectionsIso P valid atlas hA T c d hc hd U)
    (chartLawSectionsIso_projection P valid atlas hA T c d hc hd U)


/-- The actual affine Law quotient comparison respects its structure ring. -/
def chartLawSectionsAlgEquiv (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (U : T.base.affineOpens) :
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
    D.right.val.obj (op U.1) ≃ₐ[Γ(T.base, U.1)] (C.right.val.obj (op U.1) ⧸
      chartImageIdeal P valid atlas hA T c d U) :=
  quotientAlgEquivOfReadout _ _ U.1 (originalLawProjection P valid atlas hA T)
    (chartImageIdeal P valid atlas hA T c d U)
    (chartLawSectionsIso P valid atlas hA T c d hc hd U)
    (chartLawSectionsIso_projection P valid atlas hA T c d hc hd U)


/-- The actual Law sections are the quotient by the original coefficient ideal. -/
def chartLawOriginalSectionsAlgEquiv (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hc : c.PreservesOperations) (hd : d.PreservesInputs)
    (U : T.base.affineOpens) :
    let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
    D.right.val.obj (op U.1) ≃ₐ[Γ(T.base, U.1)]
      (AffineSymmetricAlgebra P valid atlas hA T U ⧸ atlasPieceIdeal P valid atlas hA T c d U) := by
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
  letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
  exact (chartLawSectionsAlgEquiv P valid atlas hA T c d hc hd U).trans
    (Ideal.quotientEquivAlg (atlasPieceIdeal P valid atlas hA T c d U)
      (chartImageIdeal P valid atlas hA T c d U) (chartAmbientAlgEquiv P valid atlas hA T U) rfl).symm




end SHIGURE.StackQuantities.ResidualOriginalAffineQuotients
