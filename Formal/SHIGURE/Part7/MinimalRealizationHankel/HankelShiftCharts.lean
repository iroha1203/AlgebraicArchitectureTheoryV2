import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRank
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelChartEquations

/-!
# Detecting the sheaf shift conditions by matrix equations

Theorem 23.10 asks that the shifted map kill the source kernel and
land in the target image. On a joint pivot chart these conditions are
two matrix equalities over the actual coefficient ring.

## Implementation notes

The intermediate calculation factors the shifted map through the
unshifted maps on the two ends. Such a factorization can be checked
by affine sections. Its two consequences for the kernel and cokernel
are local equalities of sheaf maps, so the auxiliary factors need not
agree on overlaps.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent SHIGURE.RepairCharts

noncomputable section

universe u

section Matrices

variable {R : Type*} [CommRing R] {I : Type*} {J : Type*}
variable {I' : Type*} {J' : Type*} {r r' : ℕ}
variable [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
variable [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-- The two shift equations over a coefficient ring on source and target
pivot charts. These expressions only use entries and the pivot inverses. -/
def ShiftEquations (p : Pivot I J r) (q : Pivot I' J' r')
    (A : Matrix I J R) (B : Matrix I' J' R) (G : Matrix I' J R) : Prop :=
  G * rightInverse p A * projection p A = G ∧ inclusion q B * retraction q * G = G

variable {p : Pivot I J r} {q : Pivot I' J' r'} {A : Matrix I J R} {B : Matrix I' J' R}

/-- Equivalence with a factor through the two given ambient matrices. -/
theorem shiftEquations_iff_factor (ha : p.Valid A) (hb : q.Valid B) (G : Matrix I' J R) :
    ShiftEquations p q A B G ↔ ∃ L : Matrix J' I R, B * L * A = G := by
  constructor
  · rintro ⟨hk, hi⟩
    refine ⟨rightInverse q B * operation p q A G * retraction p, ?_⟩
    rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc B, mul_rightInverse hb,
      Matrix.mul_assoc _ (retraction p), retraction_mul ha]
    exact operation_equation ha hb G ((kills_iff_equation ha _).mpr hk)
      ((lands_iff_equation hb _).mpr hi)
  · rintro ⟨L, rfl⟩
    constructor
    · rw [Matrix.mul_assoc _ A, mul_rightInverse ha, Matrix.mul_assoc, inclusion_projection ha]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (retraction q),
        retraction_mul hb, inclusion_projection hb]

end Matrices

variable {X : Scheme.{u}} {M N P Q : X.Modules} {m n l k r r' : ℕ}
variable (α : M ≅ freeModule X m) (β : N ≅ freeModule X n)
variable (γ : P ≅ freeModule X l) (δ : Q ≅ freeModule X k)
variable (f : M ⟶ N) (g : P ⟶ Q) (z : M ⟶ Q)

/-- A factorization through section modules in their chosen free coordinates
is exactly a factorization of the three framed matrices. -/
theorem section_factor_iff (U : X.affineOpens) :
    (∃ L : N.val.obj (op U.1) ⟶ P.val.obj (op U.1),
      f.val.app (op U.1) ≫ L ≫ g.val.app (op U.1) = z.val.app (op U.1)) ↔
    ∃ L : Matrix (Fin l) (Fin n) Γ(X, U.1),
      framedMatrix γ δ g U.1 * L * framedMatrix α β f U.1 = framedMatrix α δ z U.1 := by
  let a := portSections α U.1
  let b := portSections β U.1
  let c := portSections γ U.1
  let d := portSections δ U.1
  let F : M.val.obj (op U.1) →ₗ[Γ(X, U.1)] N.val.obj (op U.1) := (f.val.app (op U.1)).hom
  let G : P.val.obj (op U.1) →ₗ[Γ(X, U.1)] Q.val.obj (op U.1) := (g.val.app (op U.1)).hom
  let Z : M.val.obj (op U.1) →ₗ[Γ(X, U.1)] Q.val.obj (op U.1) := (z.val.app (op U.1)).hom
  have he (L : N.val.obj (op U.1) ⟶ P.val.obj (op U.1)) :
      (f.val.app (op U.1) ≫ L ≫ g.val.app (op U.1) = z.val.app (op U.1)) ↔
      framedMatrix γ δ g U.1 * LinearMap.toMatrix' ((b.arrowCongr c) L.hom) *
        framedMatrix α β f U.1 = framedMatrix α δ z U.1 := by
    let W : N.val.obj (op U.1) →ₗ[Γ(X, U.1)] P.val.obj (op U.1) := L.hom
    rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul, Matrix.toLin'_mul,
      Matrix.toLin'_toMatrix', framedMatrix_toLin, framedMatrix_toLin, framedMatrix_toLin]
    change _ ↔ (((c.arrowCongr d) G).comp ((b.arrowCongr c) W)).comp ((a.arrowCongr b) F) =
      (a.arrowCongr d) Z
    rw [← LinearEquiv.arrowCongr_comp b c d W G,
      ← LinearEquiv.arrowCongr_comp a b d F (G.comp W), (a.arrowCongr d).injective.eq_iff]
    exact ⟨fun h => congrArg ModuleCat.Hom.hom h, fun h => ModuleCat.hom_ext h⟩
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨_, (he L).mp hL⟩
  · rintro ⟨L, hL⟩
    obtain ⟨a, rfl⟩ := LinearMap.toMatrix'.surjective L
    obtain ⟨t, rfl⟩ := (b.arrowCongr c).surjective a
    exact ⟨ModuleCat.ofHom t, (he _).mpr hL⟩

/-- An induced map on images yields a factor through the ambient modules
on each affine open, by splitting the two prescribed-rank images there. -/
theorem section_factor_of_images
    (hf : MinorCondition α β f r) (hg : MinorCondition γ δ g r')
    (T : image f ⟶ image g) (hT : factorThruImage f ≫ T ≫ image.ι g = z)
    (U : X.affineOpens) :
    ∃ L : N.val.obj (op U.1) ⟶ P.val.obj (op U.1),
      f.val.app (op U.1) ≫ L ≫ g.val.app (op U.1) = z.val.app (op U.1) := by
  have he := image_rank_of_minors α β f hf
  have he' := image_rank_of_minors γ δ g hg
  letI := image_dual_epi_of_minors α β f hf
  obtain ⟨b, hb⟩ := affine_observation_retraction (image.ι f) he.1 (frame_finite β) U
  letI := (affineSections_finiteLocallyFree (image g) he'.1 U).projective
  have ha := affineSections_surjective_of_epi (factorThruImage g)
    (frame_finite γ).quasiCoherent he'.1.quasiCoherent U
  let r : P.val.obj (op U.1) →ₗ[Γ(X, U.1)] (image g).val.obj (op U.1) :=
    ((factorThruImage g).val.app (op U.1)).hom
  obtain ⟨a, ha⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  let E : X.Modules ⥤ ModuleCat Γ(X, U.1) := SheafOfModules.evaluation X.ringCatSheaf (op U.1)
  let B : E.obj N ⟶ E.obj (image f) := ModuleCat.ofHom b
  let A : E.obj (image g) ⟶ E.obj P := ModuleCat.ofHom a
  have hb' : E.map (image.ι f) ≫ B = 𝟙 _ := ModuleCat.hom_ext hb
  have ha' : A ≫ E.map (factorThruImage g) = 𝟙 _ := ModuleCat.hom_ext ha
  refine ⟨B ≫ E.map T ≫ A, ?_⟩
  change E.map f ≫ (B ≫ E.map T ≫ A) ≫ E.map g = E.map z
  have hf' := congrArg E.map (image.fac f)
  have hg' := congrArg E.map (image.fac g)
  rw [Functor.map_comp] at hf' hg'
  rw [← hf', ← hg', ← hT, E.map_comp, E.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ B, hb', Category.id_comp, ← Category.assoc A, ha', Category.id_comp]

/-- Transport an auxiliary factor from affine sections to restricted sheaves.
No map is chosen between the two state sheaves at this step. -/
theorem restrict_factor_of_sections (U : X.affineOpens)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (hP : IsQuasiCoherentModule P) (hQ : IsQuasiCoherentModule Q)
    (L : N.val.obj (op U.1) ⟶ P.val.obj (op U.1))
    (hL : f.val.app (op U.1) ≫ L ≫ g.val.app (op U.1) = z.val.app (op U.1)) :
    let F := Scheme.Modules.restrictFunctor U.property.fromSpec
    ∃ l : F.obj N ⟶ F.obj P, F.map f ≫ l ≫ F.map g = F.map z := by
  let T := tilde.functor Γ(X, U.1)
  let b := affineSectionsTildeIso N hN U
  let c := affineSectionsTildeIso P hP U
  refine ⟨b.inv ≫ T.map L ≫ c.hom, ?_⟩
  apply (cancel_epi (affineSectionsTildeIso M hM U).hom).1
  rw [← Category.assoc, ← affineSectionsTildeIso_naturality f hM hN U,
    ← affineSectionsTildeIso_naturality z hM hQ U, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc, ← affineSectionsTildeIso_naturality g hP hQ U,
    ← T.map_comp_assoc L, ← T.map_comp_assoc, hL]

/-- On a prescribed-rank pair of maps every induced operation satisfies
the two matrix equations on every joint chart. -/
theorem shiftEquations_of_operation
    (hf : MinorCondition α β f r) (hg : MinorCondition γ δ g r')
    (T : image f ⟶ image g) (hT : factorThruImage f ≫ T ≫ image.ι g = z)
    (U : X.affineOpens) {p : Pivot (Fin n) (Fin m) r} {q : Pivot (Fin k) (Fin l) r'}
    (hp : p.Valid (framedMatrix α β f U.1)) (hq : q.Valid (framedMatrix γ δ g U.1)) :
    ShiftEquations p q (framedMatrix α β f U.1) (framedMatrix γ δ g U.1)
      (framedMatrix α δ z U.1) := by
  apply (shiftEquations_iff_factor hp hq _).mpr
  apply (section_factor_iff α β γ δ f g z U).mp
  exact section_factor_of_images α β γ δ f g z hf hg T hT U

/-- The two chart equations imply both conditions on actual sheaf maps.
The auxiliary matrix factor can vary from one neighbourhood to the next. -/
theorem kernel_image_of_shiftEquations
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ (p : Pivot (Fin n) (Fin m) r) (q : Pivot (Fin k) (Fin l) r'),
        p.Valid (framedMatrix α β f U.1) ∧ q.Valid (framedMatrix γ δ g U.1) ∧
          ShiftEquations p q (framedMatrix α β f U.1) (framedMatrix γ δ g U.1)
            (framedMatrix α δ z U.1)) :
    kernel.ι f ≫ z = 0 ∧ ∃ j : image z ⟶ image g, j ≫ image.ι g = image.ι z := by
  have both (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧
      (Scheme.Modules.restrictFunctor U.property.fromSpec).map (kernel.ι f ≫ z) = 0 ∧
      (Scheme.Modules.restrictFunctor U.property.fromSpec).map (z ≫ cokernel.π g) = 0 := by
    obtain ⟨U, hx, p, q, hp, hq, he⟩ := h x
    obtain ⟨L, hL⟩ := (section_factor_iff α β γ δ f g z U).mpr
      ((shiftEquations_iff_factor hp hq _).mp he)
    obtain ⟨u, hu⟩ := restrict_factor_of_sections f g z U (frame_finite α).quasiCoherent
      (frame_finite β).quasiCoherent (frame_finite γ).quasiCoherent
      (frame_finite δ).quasiCoherent L hL
    let F := Scheme.Modules.restrictFunctor U.property.fromSpec
    refine ⟨U, hx, ?_, ?_⟩
    · rw [Functor.map_comp, ← hu, ← Category.assoc, ← F.map_comp, kernel.condition,
        F.map_zero, zero_comp]
    · rw [Functor.map_comp, ← hu, Category.assoc, Category.assoc, ← F.map_comp,
        cokernel.condition, F.map_zero, comp_zero, comp_zero]
  have hz : z ≫ cokernel.π g = 0 := by
    apply moduleHom_eq_of_open_pullbacks
    intro x
    obtain ⟨U, hx, _, hU⟩ := both x
    refine ⟨_, U.property.fromSpec, U.property.primeIdealOf ⟨x, hx⟩, inferInstance,
      U.property.fromSpec_primeIdealOf ⟨x, hx⟩, ?_⟩
    apply map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec)
    rw [hU, Functor.map_zero]
  constructor
  · apply moduleHom_eq_of_open_pullbacks
    intro x
    obtain ⟨U, hx, hU, _⟩ := both x
    refine ⟨_, U.property.fromSpec, U.property.primeIdealOf ⟨x, hx⟩, inferInstance,
      U.property.fromSpec_primeIdealOf ⟨x, hx⟩, ?_⟩
    apply map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec)
    rw [hU, Functor.map_zero]
  · have hi : image.ι z ≫ cokernel.π g = 0 :=
      zero_of_epi_comp (factorThruImage z) (by rw [image.fac_assoc, hz])
    refine ⟨kernel.lift (cokernel.π g) (image.ι z) hi ≫ (Abelian.imageIsoImage g).hom, ?_⟩
    rw [Category.assoc, Abelian.imageIsoImage_hom_comp_image_ι, kernel.lift_ι]

end

end SHIGURE.MinimalScheme.HankelChart
