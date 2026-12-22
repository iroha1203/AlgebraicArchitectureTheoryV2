import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRank
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelChartEquations
import Formal.SHIGURE.Part2.MinimalScheme.LinearLaws

/-!
# Image coordinates on the joint Hankel charts

A pivot in the unshifted matrix gives an explicit coordinate system
for the actual sections of the state sheaf in Theorem 23.10. In these
coordinates the input, operation, and observation have the three
matrix formulas used to test the written Laws.

## Implementation notes

The coordinate system is obtained by reading the selected rows of
the image inclusion. An inverse comes from the section of the pivot
quotient. The comparison is made on the actual affine sections so
that no global choice of a state basis is required.
-/

namespace SHIGURE.MinimalScheme.HankelChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent SHIGURE.RepairCharts

noncomputable section

universe u

variable {X : Scheme.{u}} {M N P : X.Modules} {m n r : ℕ}
variable (U : X.affineOpens)

/-- Matrices of actual section maps in a pair of finite bases on the chosen
affine chart. This includes state sheaves that are only locally free. -/
def sectionMatrix (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1)))
    (b : N.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin n → Γ(X, U.1))) (f : M ⟶ N) :
    Matrix (Fin n) (Fin m) Γ(X, U.1) :=
  LinearMap.toMatrix' ((a.arrowCongr b) (f.val.app (op U.1)).hom)

/-- The framed matrix is the special case of the section matrix for the
fixed ambient frames. -/
theorem sectionMatrix_framed (a : M ≅ freeModule X m) (b : N ≅ freeModule X n)
    (f : M ⟶ N) :
    sectionMatrix U (portSections a U.1) (portSections b U.1) f = framedMatrix a b f U.1 := by
  apply Matrix.toLin'.injective
  rw [sectionMatrix, Matrix.toLin'_toMatrix', framedMatrix_toLin]
  rfl

/-- The product formula reads composites in the order used for public words. -/
theorem sectionMatrix_comp (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1)))
    (b : N.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin n → Γ(X, U.1)))
    (c : P.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin r → Γ(X, U.1)))
    (f : M ⟶ N) (g : N ⟶ P) :
    sectionMatrix U a c (f ≫ g) = sectionMatrix U b c g * sectionMatrix U a b f := by
  let F : M.val.obj (op U.1) →ₗ[Γ(X, U.1)] N.val.obj (op U.1) := (f.val.app (op U.1)).hom
  let G : N.val.obj (op U.1) →ₗ[Γ(X, U.1)] P.val.obj (op U.1) := (g.val.app (op U.1)).hom
  rw [sectionMatrix, sectionMatrix, sectionMatrix, ← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (LinearEquiv.arrowCongr_comp a b c F G)

/-- Cancel the chosen section bases to recover equality of the two maps
on the affine sections. -/
theorem sectionMatrix_eq_iff (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1)))
    (b : N.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin n → Γ(X, U.1))) (f g : M ⟶ N) :
    sectionMatrix U a b f = sectionMatrix U a b g ↔ f.val.app (op U.1) = g.val.app (op U.1) := by
  rw [sectionMatrix, sectionMatrix, LinearMap.toMatrix'.injective.eq_iff,
    (a.arrowCongr b).injective.eq_iff]
  exact ⟨fun h => ModuleCat.hom_ext h, fun h => congrArg ModuleCat.Hom.hom h⟩

/-- The zero expression gives the zero matrix. -/
theorem sectionMatrix_zero (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1)))
    (b : N.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin n → Γ(X, U.1))) :
    sectionMatrix U a b (0 : M ⟶ N) = 0 := by
  change LinearMap.toMatrix' ((a.arrowCongr b) 0) = _
  rw [map_zero, map_zero]

/-- The identity expression gives the identity matrix in any chosen basis. -/
theorem sectionMatrix_id (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1))) :
    sectionMatrix U a a (𝟙 M) = 1 := by
  rw [sectionMatrix, ← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  exact fun v => a.apply_symm_apply v

/-- Matrix addition evaluates the sum of two expressions. -/
theorem sectionMatrix_add (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1)))
    (b : N.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin n → Γ(X, U.1))) (f g : M ⟶ N) :
    sectionMatrix U a b (f + g) = sectionMatrix U a b f + sectionMatrix U a b g := by
  change LinearMap.toMatrix' ((a.arrowCongr b)
    ((f.val.app (op U.1)).hom + (g.val.app (op U.1)).hom)) = _
  rw [map_add, map_add]
  rfl

/-- The scalar in a written expression acts through the original structure
map of the test scheme, evaluated on this chart. -/
theorem sectionMatrix_smul {k : Type u} [CommRing k] (z : X ⟶ Spec (CommRingCat.of k))
    (a : M.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin m → Γ(X, U.1)))
    (b : N.val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin n → Γ(X, U.1))) (r : k) (f : M ⟶ N) :
    sectionMatrix U a b (coefficientScalarMap z r M ≫ f) =
      RealizationFamilies.sectionBaseMap z U.1 r • sectionMatrix U a b f := by
  rw [coefficientScalarMap_naturality, sectionMatrix, sectionMatrix,
    ← map_smul, ← map_smul]
  rfl

/-- Equality on a covering family of section modules suffices for maps of
quasi-coherent sheaves. Each open may have its own choice of coordinates. -/
theorem eq_of_affine_section_cover (f g : M ⟶ N) (hM : IsQuasiCoherentModule M)
    (hN : IsQuasiCoherentModule N)
    (h : ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ f.val.app (op V.1) = g.val.app (op V.1)) :
    f = g := by
  apply moduleHom_eq_of_open_pullbacks
  intro x
  obtain ⟨V, hx, hv⟩ := h x
  refine ⟨_, V.property.fromSpec, V.property.primeIdealOf ⟨x, hx⟩, inferInstance,
    V.property.fromSpec_primeIdealOf ⟨x, hx⟩, ?_⟩
  apply map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback V.property.fromSpec)
  apply (cancel_epi (affineSectionsTildeIso M hM V).hom).1
  rw [← affineSectionsTildeIso_naturality f hM hN V,
    ← affineSectionsTildeIso_naturality g hM hN V, hv]

variable (α : M ≅ freeModule X m) (β : N ≅ freeModule X n) (f : M ⟶ N)
variable {p : Pivot (Fin n) (Fin m) r}

/-- A surjective and injective pair factoring the chart matrix carries
the chosen pivot coordinates, without any basis of the intermediate
module as an input. -/
private theorem coordinates_of_factorization {R V W E : Type u} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup E] [Module R E]
    (a : V ≃ₗ[R] (Fin m → R)) (b : W ≃ₗ[R] (Fin n → R)) (q : V →ₗ[R] E) (i : E →ₗ[R] W)
    (hq : Function.Surjective q) (hi : Function.Injective i)
    {A : Matrix (Fin n) (Fin m) R} (hp : p.Valid A)
    (hf : Matrix.toLin' A = (a.arrowCongr b) (i.comp q)) :
    ∃ e : E ≃ₗ[R] (Fin r → R), LinearMap.toMatrix' ((a.arrowCongr e) q) = projection p A ∧
      LinearMap.toMatrix' ((e.arrowCongr b) i) = inclusion p A := by
  let c := (Matrix.toLin' (retraction (R := R) p)).comp (b.toLinearMap.comp i)
  have hA (x) : Matrix.toLin' A (a x) = b (i (q x)) := by
    rw [hf, LinearEquiv.arrowCongr_apply, a.symm_apply_apply, LinearMap.comp_apply]
  have hc (x) : c (q x) = Matrix.toLin' (projection p A) (a x) := by
    change Matrix.toLin' (retraction p) (b (i (q x))) = _
    rw [← hA, ← Matrix.toLin'_mul_apply, retraction_mul hp]
  have hb (y) : b (i y) = Matrix.toLin' (inclusion p A) (c y) := by
    obtain ⟨x, rfl⟩ := hq y
    rw [hc, ← Matrix.toLin'_mul_apply, inclusion_projection hp, hA]
  have hbij : Function.Bijective c := by
    constructor
    · intro x y hxy
      apply hi
      apply b.injective
      rw [hb, hb, hxy]
    · intro v
      refine ⟨q (a.symm (Matrix.toLin' (rightInverse p A) v)), ?_⟩
      rw [hc, a.apply_symm_apply, ← Matrix.toLin'_mul_apply, projection_rightInverse hp,
        Matrix.toLin'_one, LinearMap.id_apply]
  let e := LinearEquiv.ofBijective c hbij
  refine ⟨e, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change c (q (a.symm v)) = _
    rw [hc, a.apply_symm_apply]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change b (i (e.symm v)) = _
    rw [hb]
    exact congrArg (Matrix.toLin' (inclusion p A)) (e.apply_symm_apply v)

/-- Every image section has coordinates given by the chosen rows, and in
those coordinates the quotient and inclusion are the pivot factors. -/
theorem exists_image_coordinates (hm : MinorCondition α β f r)
    (hp : p.Valid (framedMatrix α β f U.1)) :
    ∃ e : (image f).val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin r → Γ(X, U.1)),
      sectionMatrix U (portSections α U.1) e (factorThruImage f) =
          projection p (framedMatrix α β f U.1) ∧
        sectionMatrix U e (portSections β U.1) (image.ι f) =
          inclusion p (framedMatrix α β f U.1) := by
  let A := framedMatrix α β f U.1
  let a := portSections α U.1
  let b := portSections β U.1
  let q : M.val.obj (op U.1) →ₗ[Γ(X, U.1)] (image f).val.obj (op U.1) :=
    ((factorThruImage f).val.app (op U.1)).hom
  let i : (image f).val.obj (op U.1) →ₗ[Γ(X, U.1)] N.val.obj (op U.1) :=
    ((image.ι f).val.app (op U.1)).hom
  have he := image_rank_of_minors α β f hm
  letI := image_dual_epi_of_minors α β f hm
  obtain ⟨t, ht⟩ := affine_observation_retraction (image.ι f) he.1 (frame_finite β) U
  have hi : Function.Injective i := Function.LeftInverse.injective (g := t)
    (fun x => LinearMap.congr_fun ht x)
  have hq : Function.Surjective q :=
    affineSections_surjective_of_epi (factorThruImage f) (frame_finite α).quasiCoherent
      he.1.quasiCoherent U
  have hf : (f.val.app (op U.1)).hom = i.comp q := by
    change (f.val.app (op U.1)).hom = ((factorThruImage f ≫ image.ι f).val.app (op U.1)).hom
    rw [image.fac]
  have hA : Matrix.toLin' A = (a.arrowCongr b) (i.comp q) := by
    rw [framedMatrix_toLin, hf]
    rfl
  exact coordinates_of_factorization a b q i hq hi hp hA

/-- The local basis for the actual state module, identified by its two
pivot factor equations. -/
def imageCoordinates (hm : MinorCondition α β f r)
    (hp : p.Valid (framedMatrix α β f U.1)) :
    (image f).val.obj (op U.1) ≃ₗ[Γ(X, U.1)] (Fin r → Γ(X, U.1)) :=
  Classical.choose (exists_image_coordinates U α β f hm hp)

/-- In the chosen state coordinates the quotient is the selected rows. -/
theorem imageCoordinates_projection (hm : MinorCondition α β f r)
    (hp : p.Valid (framedMatrix α β f U.1)) :
    sectionMatrix U (portSections α U.1) (imageCoordinates U α β f hm hp)
      (factorThruImage f) = projection p (framedMatrix α β f U.1) :=
  (Classical.choose_spec (exists_image_coordinates U α β f hm hp)).1

/-- In the chosen state coordinates the inclusion is the selected columns
multiplied by the inverse pivot. -/
theorem imageCoordinates_inclusion (hm : MinorCondition α β f r)
    (hp : p.Valid (framedMatrix α β f U.1)) :
    sectionMatrix U (imageCoordinates U α β f hm hp) (portSections β U.1)
      (image.ι f) = inclusion p (framedMatrix α β f U.1) :=
  (Classical.choose_spec (exists_image_coordinates U α β f hm hp)).2

/-- The operation induced by a shifted map is the regular pivot formula on
the chart. The auxiliary section bases disappear from the formula. -/
theorem imageCoordinates_operation {P Q : X.Modules} {m' n' r' : ℕ}
    (γ : P ≅ freeModule X m') (δ : Q ≅ freeModule X n') (g : P ⟶ Q)
    {p' : Pivot (Fin n') (Fin m') r'} (hf : MinorCondition α β f r)
    (hg : MinorCondition γ δ g r') (hp : p.Valid (framedMatrix α β f U.1))
    (hp' : p'.Valid (framedMatrix γ δ g U.1)) (T : image f ⟶ image g) (z : M ⟶ Q)
    (hz : factorThruImage f ≫ T ≫ image.ι g = z) :
    sectionMatrix U (imageCoordinates U α β f hf hp) (imageCoordinates U γ δ g hg hp') T =
      operation p p' (framedMatrix α β f U.1) (framedMatrix α δ z U.1) := by
  symm
  apply operation_unique hp hp'
  rw [← imageCoordinates_projection U α β f hf hp, ← imageCoordinates_inclusion U γ δ g hg hp',
    ← sectionMatrix_comp, ← sectionMatrix_comp, hz, sectionMatrix_framed]

end

end SHIGURE.MinimalScheme.HankelChart
