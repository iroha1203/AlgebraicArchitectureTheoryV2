import Formal.SHIGURE.Part2.Quotient.BasedRealizationGeometry
import Formal.SHIGURE.Part2.Marked.LineMarkedSchemes

/-! # Native singleton frame groups and the empty line coefficient scheme

A unique sort identifies the actual constant-rank frame group with its
actual general linear factor. The empty line presentation has no chart
variables or residual equations, so its actual based scheme is Spec k.

## Implementation notes
The group isomorphism is reflected from the fully faithful group-valued
Yoneda embedding, using natural multiplicative native point bijections.
The scheme comparison uses the original sole basis chart and the actual
empty polynomial algebra, preserving its original coefficient base map.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

/-- The native GL point classifier also preserves the actual native group law. -/
private def constantFrameGLPointsMulEquiv (k : Type u) [CommRing k] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (generalLinearScheme (CommRingCat.of k) n).X) ≃*
      Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤) where
  toEquiv := generalLinearSchemePoints (CommRingCat.of k) n T
  map_mul' x y := generalLinearSchemePoints_mul (CommRingCat.of k) n T x y

/-- Evaluation at the original unique index is multiplicative and invertible. -/
private def uniquePiMulEquiv (I : Type*) [Unique I] (A : Type*) [Mul A] : (I → A) ≃* A where
  toFun f := f default
  invFun a _ := a
  left_inv f := by
    funext i
    exact congrArg f (Subsingleton.elim default i)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Native constant-rank frame points are precisely their original
unique GL matrix factor, on every actual coefficient-base test scheme. -/
private def constantUniqueFramePoints (k : Type u) [CommRing k]
    {sig : Signature.{u}} [Unique sig.SortType] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (frameGroup (k := k) (sig := sig) (fun _ => n)).X) ≃*
      (T ⟶ (generalLinearScheme (CommRingCat.of k) n).X) :=
  (frameGroupPointsMulEquiv (k := k) (sig := sig) (fun _ => n) T).trans
    ((uniquePiMulEquiv sig.SortType (Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤))).trans
      (constantFrameGLPointsMulEquiv k n T).symm)

/-- The actual matrix factor of these native point maps is the original
frame coefficient evaluated at its original unique sort. -/
private theorem constantUniqueFramePoints_read (k : Type u) [CommRing k]
    {sig : Signature.{u}} [Unique sig.SortType] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ (frameGroup (k := k) (sig := sig) (fun _ => n)).X) :
    generalLinearSchemePoints (CommRingCat.of k) n T (constantUniqueFramePoints k n T x) =
      frameGroupPoints (k := k) (sig := sig) (fun _ => n) T x default :=
  (constantFrameGLPointsMulEquiv k n T).apply_symm_apply _

/-- These multiplicative native point maps commute with every actual test morphism. -/
private theorem constantUniqueFramePoints_natural (k : Type u) [CommRing k]
    {sig : Signature.{u}} [Unique sig.SortType] (n : ℕ)
    {T U : Over (Spec (CommRingCat.of k))} (f : U ⟶ T)
    (x : T ⟶ (frameGroup (k := k) (sig := sig) (fun _ => n)).X) :
    constantUniqueFramePoints k n U (f ≫ x) = f ≫ constantUniqueFramePoints k n T x := by
  apply (generalLinearSchemePoints (CommRingCat.of k) n U).injective
  rw [constantUniqueFramePoints_read, generalLinearSchemePoints_natural,
    constantUniqueFramePoints_read, frameGroupPoints_natural]

/-- The actual group-valued represented point functors are naturally
isomorphic through their original unique matrix factor. -/
private def constantUniqueFrameYonedaIso (k : Type u) [CommRing k]
    {sig : Signature.{u}} [Unique sig.SortType] (n : ℕ) :
    (yonedaGrp (C := Over (Spec (CommRingCat.of k)))).obj
        (frameGroup (k := k) (sig := sig) (fun _ => n)) ≅
      (yonedaGrp (C := Over (Spec (CommRingCat.of k)))).obj
        (generalLinearScheme (CommRingCat.of k) n) :=
  NatIso.ofComponents (fun T => MulEquiv.toGrpIso (constantUniqueFramePoints k n T.unop)) (by
    intro T U f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact constantUniqueFramePoints_natural k n f.unop x)

/-- For any actual unique sort, the actual constant-rank frame group is
its native GL factor; this applies independently to both line signatures. -/
def frameGroupConstantUniqueIso (k : Type u) [CommRing k]
    {sig : Signature.{u}} [Unique sig.SortType] (n : ℕ) :
    frameGroup (k := k) (sig := sig) (fun _ => n) ≅ generalLinearScheme (CommRingCat.of k) n :=
  (yonedaGrpFullyFaithful (C := Over (Spec (CommRingCat.of k)))).preimageIso
    (constantUniqueFrameYonedaIso k n)

/-- The reflected native group isomorphism has exactly its original
all-test matrix-factor formula. -/
theorem frameGroupConstantUniqueIso_points (k : Type u) [CommRing k]
    {sig : Signature.{u}} [Unique sig.SortType] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ (frameGroup (k := k) (sig := sig) (fun _ => n)).X) :
    generalLinearSchemePoints (CommRingCat.of k) n T
      (x ≫ (frameGroupConstantUniqueIso k n).hom.hom.hom) =
        frameGroupPoints (k := k) (sig := sig) (fun _ => n) T x default := by
  have h := congrArg (fun α => (α.app (op T)) x)
    ((yonedaGrpFullyFaithful (C := Over (Spec (CommRingCat.of k)))).map_preimage
      (constantUniqueFrameYonedaIso (sig := sig) k n).hom)
  change x ≫ (frameGroupConstantUniqueIso k n).hom.hom.hom = constantUniqueFramePoints k n T x at h
  rw [h]
  exact constantUniqueFramePoints_read k n T x

/-- The original rank-one basis chart selects its sole named generator in its sole sort. -/
private def lineBasedChart : Marked.ChartIndex (sig := Marked.Examples.lineSignature.{u})
    (fun _ => 1) (fun _ => 1) := fun _ => (OrderIso.refl (Fin 1)).toOrderEmbedding

/-- The original empty line chart has no unselected marking entries and no primitive coefficients. -/
private instance lineBasedChartVariable_isEmpty : IsEmpty (Marked.ChartVariable lineBasedChart) :=
  ⟨fun v => by
    rcases v with v | v
    · rcases v with ⟨s, i, j, hj⟩
      exact hj ⟨j, rfl⟩
    · rcases v with ⟨e, a⟩
      rcases e with e | e <;> exact nomatch e⟩

/-- The written empty Law imposes no residual equations on the original sole chart. -/
private theorem lineBasedChartLawIdeal_eq_bot (k : Type u) [CommRing k] :
    Marked.chartLawIdeal (fun _ => 1) lineBasedChart (Marked.Examples.lineLaws k) = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Marked.chartLawIdeal_le_iff]
  rintro (⟨l, i, j⟩ | ⟨l, j, m⟩) <;> exact nomatch l

/-- The original sole chart coefficient algebra is the actual coefficient ring. -/
private def lineBasedChartRingEquiv (k : Type u) [CommRing k] :
    Marked.ChartRing (fun _ => 1) lineBasedChart (Marked.Examples.lineLaws k) ≃ₐ[k] k :=
  ((Ideal.quotientEquivAlgOfEq k (lineBasedChartLawIdeal_eq_bot k)).trans
    (AlgEquiv.quotientBot k (Marked.ChartAmbient k lineBasedChart))).trans
      (MvPolynomial.isEmptyAlgEquiv k (Marked.ChartVariable lineBasedChart))

/-- The original sole line chart is Spec k through its actual coefficient algebra map. -/
private def lineBasedChartPointIso (k : Type u) [CommRing k] :
    Over.mk (Marked.chartBase (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 1) lineBasedChart) ≅
      Over.mk (𝟙 (Spec (CommRingCat.of k))) := by
  refine Over.isoMk
    (Scheme.Spec.mapIso (lineBasedChartRingEquiv k).symm.toRingEquiv.toCommRingCatIso.op) ?_
  change Spec.map (CommRingCat.ofHom (lineBasedChartRingEquiv k).symm.toRingHom) ≫
      𝟙 (Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k _))
  apply (Category.comp_id _).trans
  congr 1

/-- The original sole basis chart is the entire actual based-realization scheme. -/
private def lineBasedChartSchemeIso (k : Type u) [CommRing k] :
    Over.mk (Marked.chartBase (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 1) lineBasedChart) ≅
      Over.mk (basedSchemeBase (Marked.Examples.lineLaws k) (fun _ => 1)) := by
  let f := Marked.chartInclusion (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 1) lineBasedChart
  haveI : IsOpenImmersion f := inferInstanceAs
    (IsOpenImmersion ((Marked.markedGlueData (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 1)).ι lineBasedChart))
  haveI : Surjective f := by
    refine ⟨fun x => ?_⟩
    obtain ⟨J, y, hy⟩ := (Marked.markedGlueData (Marked.Examples.lineLaws k)
      (fun _ => 1) (fun _ => 1)).ι_jointly_surjective x
    have hJ : J = lineBasedChart := by
      funext s
      apply OrderEmbedding.range_inj.mp
      rw [Set.range_eq_univ.mpr (Finite.surjective_of_injective (J s).injective),
        Set.range_eq_univ.mpr (Finite.surjective_of_injective (lineBasedChart s).injective)]
    subst J
    exact ⟨y, hy⟩
  haveI : IsIso f := (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨inferInstance, inferInstance⟩
  exact Over.isoMk (asIso f)
    (Marked.chartInclusion_base (Marked.Examples.lineLaws k) (fun _ => 1) (fun _ => 1) lineBasedChart)

/-- The actual based scheme for the original empty rank-one line
presentation is the actual coefficient spectrum, over that same spectrum. -/
def lineBasedSchemePointIso (k : Type u) [CommRing k] :
    Over.mk (basedSchemeBase (Marked.Examples.lineLaws k) (fun _ => 1)) ≅
      Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  (lineBasedChartSchemeIso k).symm ≪≫ lineBasedChartPointIso k

end
end SHIGURE.RealizationFamilies.Quotient
