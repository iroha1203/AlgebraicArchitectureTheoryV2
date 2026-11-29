import Formal.SHIGURE.Part2.Schemes.ResidualAlgebraAffineChartQuotients

/-! # Actual quotient sections on every affine open

Quasi-coherent coequalizers and the symmetric-algebra generator formula
identify the quotient of the full source with the original affine ideal
quotient. Epimorphisms are used on affine sections through quasi-coherence.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.ResidualAlgebraAffineSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.StackQuantities

universe u

/-- Cancellation API for `sectionsIso_projection`: the inverse of the section
comparison removes the intermediate coequalizer coordinates. -/
private theorem iso_readout_cancel {K : Type*} [Category K]
    {W B D H : K} (p : W ⟶ B) (e : B ≅ D) (k : B ⟶ H) :
    (p ≫ e.hom) ≫ e.inv ≫ k = p ≫ k := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

section Rings
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {B A : CommRingCat.{u}} (f g : B ⟶ A)
  (s : SymmetricAlgebra R M ≃+* B) (v : M → A)
  (scalars : ∀ r : R, f (s (algebraMap R (SymmetricAlgebra R M) r)) =
    g (s (algebraMap R (SymmetricAlgebra R M) r)))
  (leftGenerator : ∀ m, f (s (SymmetricAlgebra.ι R M m)) = v m)
  (rightGenerator : ∀ m, g (s (SymmetricAlgebra.ι R M m)) = 0)
  (J : Ideal A) (image : ∀ a, a ∈ J ↔ ∃ m, v m = a)

include s v scalars leftGenerator rightGenerator image in
/-- Cofork compatibility for `idealCofork`, derived from the supplied scalar
agreement, generator formulas, and identification of the generator image with `J`. -/
private theorem quotient_condition :
    f ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) =
      g ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) := by
  ext b
  obtain ⟨a, rfl⟩ := s.surjective b
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact congrArg (Ideal.Quotient.mk J) (scalars r)
  | ι m =>
    change Ideal.Quotient.mk J (f (s (SymmetricAlgebra.ι R M m))) =
      Ideal.Quotient.mk J (g (s (SymmetricAlgebra.ι R M m)))
    rw [leftGenerator, rightGenerator, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact (image (v m)).mpr ⟨m, rfl⟩
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The ideal-quotient cofork used in `idealCoequalizerIso`, with compatibility
provided by `quotient_condition` from the specified generator coordinates. -/
private def idealCofork : Cofork f g :=
  Cofork.ofπ (CommRingCat.ofHom (Ideal.Quotient.mk J))
    (quotient_condition f g s v scalars leftGenerator rightGenerator J image)

/-- Universal-property data for `idealCofork`: the supplied image description
lets every competing cofork descend uniquely through the ideal quotient. -/
private def idealCofork_isColimit :
    IsColimit (idealCofork f g s v scalars leftGenerator rightGenerator J image) := by
  refine Cofork.IsColimit.mk _ (fun c => CommRingCat.ofHom
    (Ideal.Quotient.lift J c.π.hom (fun a ha => ?_))) ?_ ?_
  · obtain ⟨m, rfl⟩ := (image a).mp ha
    have h := congrArg (fun k : B ⟶ c.pt => k (s (SymmetricAlgebra.ι R M m))) c.condition
    change c.π (f (s (SymmetricAlgebra.ι R M m))) =
      c.π (g (s (SymmetricAlgebra.ι R M m))) at h
    simpa only [leftGenerator, rightGenerator, map_zero] using h
  · intro c
    ext a
    rfl
  · intro c k hk
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (fun l : A ⟶ c.pt => l a) hk

/-- Coefficient comparison for `coefficientIso`, obtained by uniqueness of
coequalizers from the ideal-quotient universal property. -/
private def idealCoequalizerIso : coequalizer f g ≅ CommRingCat.of (A ⧸ J) :=
  (coequalizerIsCoequalizer f g).coconePointUniqueUpToIso
    (idealCofork_isColimit f g s v scalars leftGenerator rightGenerator J image)

/-- Projection API for `idealCoequalizerIso`, identifying the coequalizer
projection with the ideal quotient map in the supplied generator coordinates. -/
private theorem idealCoequalizerIso_projection :
    coequalizer.π f g ≫
      (idealCoequalizerIso f g s v scalars leftGenerator rightGenerator J image).hom =
        CommRingCat.ofHom (Ideal.Quotient.mk J) :=
  (coequalizerIsCoequalizer f g).comp_coconePointUniqueUpToIso_hom
    (idealCofork_isColimit f g s v scalars leftGenerator rightGenerator J image)
    WalkingParallelPair.one
end Rings

section Schemes
variable {X : Scheme.{u}} (E : X.Modules) (sourceQC : IsQuasiCoherentModule E)
  (C : Under X.sheaf) (ambientQC : IsQuasiCoherentSheafAlgebra C)
  (N : X.Modules) (targetQC : IsQuasiCoherentModule N) (q : E ⟶ N) [Epi q]
  (j : N ⟶ algebraUnderlyingModule C) (U : X.affineOpens)
  (J : Ideal (C.right.val.obj (op U.1)))
  (source : J ≃ N.val.obj (op U.1))
  (coordinates : ∀ a : J, j.val.app (op U.1) (source a) = a.val)

include sourceQC targetQC source coordinates in
/-- Image API for `coefficientIso`: quasi-coherence and the epimorphic source
map turn the supplied ideal coordinates into the image of affine source sections. -/
private theorem source_image (a : C.right.val.obj (op U.1)) :
    a ∈ J ↔ ∃ m, (q ≫ j).val.app (op U.1) m = a := by
  exact (ResidualAlgebraAffineChartQuotients.affine_source_range sourceQC targetQC q C j U
    _ J (RingEquiv.refl _) source coordinates a).symm

/-- Scalar compatibility for `coefficientIso`: both symmetric-algebra lifts
respect the structure sheaf, so their affine scalar values agree. -/
private theorem scalar_agreement (i : E ⟶ algebraUnderlyingModule C) (r : Γ(X, U.1)) :
    (SymmetricAlgebraSheaf.lift E C i).right.val.app (op U.1)
        ((SymmetricAlgebraSheaf.affineSectionIso E sourceQC U)
          (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) r)) =
      (SymmetricAlgebraSheaf.lift E C 0).right.val.app (op U.1)
        ((SymmetricAlgebraSheaf.affineSectionIso E sourceQC U)
          (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) r)) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  rw [(SymmetricAlgebraSheaf.affineSectionIso E sourceQC U).commutes]
  have hi := congrArg (fun k : X.sheaf ⟶ C.right => k.val.app (op U.1))
    (Under.w (SymmetricAlgebraSheaf.lift E C i))
  have hz := congrArg (fun k : X.sheaf ⟶ C.right => k.val.app (op U.1))
    (Under.w (SymmetricAlgebraSheaf.lift E C 0))
  exact (congrArg (fun k : X.presheaf.obj (op U.1) ⟶ C.right.val.obj (op U.1) => k r) hi).trans
    (congrArg (fun k : X.presheaf.obj (op U.1) ⟶ C.right.val.obj (op U.1) => k r) hz).symm

/-- Affine coefficient comparison used by `sectionsIso`; the symmetric-algebra
generator formula and `source_image` supply the ideal coequalizer coordinates. -/
private def coefficientIso :
    coequalizer ((SymmetricAlgebraSheaf.lift E C (q ≫ j)).right.val.app (op U.1))
      ((SymmetricAlgebraSheaf.lift E C 0).right.val.app (op U.1)) ≅
        CommRingCat.of (C.right.val.obj (op U.1) ⧸ J) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  exact idealCoequalizerIso _ _ (SymmetricAlgebraSheaf.affineSectionIso E sourceQC U).toRingEquiv
    (fun m => (q ≫ j).val.app (op U.1) m)
    (scalar_agreement E sourceQC C U (q ≫ j))
    (fun m => by
      change (SymmetricAlgebraSheaf.lift E C (q ≫ j)).right.val.app (op U.1)
        ((SymmetricAlgebraSheaf.affineSectionIso E sourceQC U) (SymmetricAlgebra.ι _ _ m)) = _
      rw [SymmetricAlgebraSheaf.affineSectionIso_ι]
      exact SymmetricAlgebraSheaf.lift_ι_apply E C (q ≫ j) (op U.1) m)
    (fun m => by
      change (SymmetricAlgebraSheaf.lift E C 0).right.val.app (op U.1)
        ((SymmetricAlgebraSheaf.affineSectionIso E sourceQC U) (SymmetricAlgebra.ι _ _ m)) = _
      rw [SymmetricAlgebraSheaf.affineSectionIso_ι]
      exact SymmetricAlgebraSheaf.lift_ι_apply E C 0 (op U.1) m)
    J (source_image E sourceQC C N targetQC q j U J source coordinates)

/-- Projection API for `coefficientIso`, transferring the coefficient
coequalizer projection to the original ideal quotient map. -/
private theorem coefficientIso_projection :
    coequalizer.π ((SymmetricAlgebraSheaf.lift E C (q ≫ j)).right.val.app (op U.1))
      ((SymmetricAlgebraSheaf.lift E C 0).right.val.app (op U.1)) ≫
        (coefficientIso E sourceQC C N targetQC q j U J source coordinates).hom =
          CommRingCat.ofHom (Ideal.Quotient.mk J) := by
  dsimp only [coefficientIso, id]
  exact idealCoequalizerIso_projection (R := Γ(X, U.1)) (M := E.val.obj (op U.1))
    _ _ _ _ _ _ _ _ _

/-- Every affine open reads the full-source quotient as the original ideal quotient. -/
def sectionsIso :
    (ResidualAlgebra.quotient E C (q ≫ j)).right.val.obj (op U.1) ≅
      CommRingCat.of (C.right.val.obj (op U.1) ⧸ J) := by
  unfold ResidualAlgebra.quotient
  exact (coequalizerAffineSectionsIso (SymmetricAlgebraSheaf.lift E C (q ≫ j))
    (SymmetricAlgebraSheaf.lift E C 0)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E sourceQC) ambientQC U).symm ≪≫
      coefficientIso E sourceQC C N targetQC q j U J source coordinates

/-- The affine section isomorphism takes the actual projection to the original quotient map. -/
theorem sectionsIso_projection :
    (ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1) ≫
      (sectionsIso E sourceQC C ambientQC N targetQC q j U J source coordinates).hom =
        CommRingCat.ofHom (Ideal.Quotient.mk J) := by
  unfold ResidualAlgebra.quotientπ ResidualAlgebra.quotient
  let z := coequalizerAffineSectionsIso
    (SymmetricAlgebraSheaf.lift E C (q ≫ j)) (SymmetricAlgebraSheaf.lift E C 0)
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E sourceQC) ambientQC U
  let k := coefficientIso E sourceQC C N targetQC q j U J source coordinates
  let p := coequalizer.π ((SymmetricAlgebraSheaf.lift E C (q ≫ j)).right.val.app (op U.1))
    ((SymmetricAlgebraSheaf.lift E C 0).right.val.app (op U.1))
  let a := coequalizer.π (SymmetricAlgebraSheaf.lift E C (q ≫ j)) (SymmetricAlgebraSheaf.lift E C 0)
  have h : p ≫ z.hom = a.right.val.app (op U.1) :=
    coequalizerAffineSectionsIso_π_hom
      (SymmetricAlgebraSheaf.lift E C (q ≫ j)) (SymmetricAlgebraSheaf.lift E C 0)
      (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E sourceQC) ambientQC U
  change a.right.val.app (op U.1) ≫ z.inv ≫ k.hom = _
  exact (congrArg (fun m => m ≫ z.inv ≫ k.hom) h.symm).trans
    ((iso_readout_cancel p z k.hom).trans
      (coefficientIso_projection E sourceQC C N targetQC q j U J source coordinates))

include sourceQC ambientQC targetQC source coordinates in
/-- The actual quotient projection has exactly the original ideal as its affine kernel. -/
theorem projection_kernel :
    RingHom.ker ((ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1)).hom = J := by
  ext a
  let z := sectionsIso E sourceQC C ambientQC N targetQC q j U J source coordinates
  have h := congrArg (fun k => k a)
    (sectionsIso_projection E sourceQC C ambientQC N targetQC q j U J source coordinates)
  change z.hom ((ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1) a) =
    Ideal.Quotient.mk J a at h
  change (ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1) a = 0 ↔ a ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h]
  exact ⟨fun hz => by rw [hz, map_zero], fun hz =>
    z.commRingCatIsoToRingEquiv.injective (by simpa only [map_zero] using hz)⟩

include sourceQC ambientQC targetQC J source coordinates in
/-- The affine kernel consists of the sections of the full original source inclusion. -/
theorem mem_kernel_iff_source (a : C.right.val.obj (op U.1)) :
    a ∈ RingHom.ker ((ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1)).hom ↔
      ∃ m, (q ≫ j).val.app (op U.1) m = a := by
  rw [projection_kernel E sourceQC C ambientQC N targetQC q j U J source coordinates]
  exact source_image E sourceQC C N targetQC q j U J source coordinates a

/-- The affine quotient comparison respects the actual structure-ring action. -/
def sectionsAlgEquiv :
    letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) :=
      (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(X, U.1) ((ResidualAlgebra.quotient E C (q ≫ j)).right.val.obj (op U.1)) :=
      ((ResidualAlgebra.quotient E C (q ≫ j)).hom.val.app (op U.1)).hom.toAlgebra
    (ResidualAlgebra.quotient E C (q ≫ j)).right.val.obj (op U.1) ≃ₐ[Γ(X, U.1)]
      (C.right.val.obj (op U.1) ⧸ J) := by
  letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) :=
    (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(X, U.1) ((ResidualAlgebra.quotient E C (q ≫ j)).right.val.obj (op U.1)) :=
    ((ResidualAlgebra.quotient E C (q ≫ j)).hom.val.app (op U.1)).hom.toAlgebra
  let z := sectionsIso E sourceQC C ambientQC N targetQC q j U J source coordinates
  refine { z.commRingCatIsoToRingEquiv with commutes' := fun r => ?_ }
  have h := congrArg (fun k => k (C.hom.val.app (op U.1) r))
    (sectionsIso_projection E sourceQC C ambientQC N targetQC q j U J source coordinates)
  have hw := congrArg
    (fun k : X.sheaf ⟶ (ResidualAlgebra.quotient E C (q ≫ j)).right =>
      k.val.app (op U.1) r) (Under.w (ResidualAlgebra.quotientπ E C (q ≫ j)))
  change (ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1)
    (C.hom.val.app (op U.1) r) =
      (ResidualAlgebra.quotient E C (q ≫ j)).hom.val.app (op U.1) r at hw
  change z.hom ((ResidualAlgebra.quotientπ E C (q ≫ j)).right.val.app (op U.1)
    (C.hom.val.app (op U.1) r)) = Ideal.Quotient.mk J (C.hom.val.app (op U.1) r) at h
  rw [hw] at h
  exact h

end Schemes
end SHIGURE.SchemeDescent.ResidualAlgebraAffineSections
