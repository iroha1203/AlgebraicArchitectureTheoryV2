import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionUnit

/-! # Composition of structural arrows of the genuine atlas source -/
noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

/-- Invertible endpoint frames let composition of local readings detect composition of the
original arrows. -/
private theorem atlasReading_comp {C : Type*} [Category C]
    {M₀ M₁ M₂ L₀ L₁ L₂ : C}
    (f : M₀ ⟶ M₁) (g : M₁ ⟶ M₂) (fg : M₀ ⟶ M₂)
    (l₀ : M₀ ≅ L₀) (l₁ : M₁ ≅ L₁) (l₂ : M₂ ≅ L₂)
    (a : L₀ ⟶ L₁) (b : L₁ ⟶ L₂) (ab : L₀ ⟶ L₂)
    (hf : f ≫ l₁.hom = l₀.hom ≫ a) (hg : g ≫ l₂.hom = l₁.hom ≫ b)
    (hfg : fg ≫ l₂.hom = l₀.hom ≫ ab) (hab : ab = a ≫ b) : fg = f ≫ g := by
  apply (cancel_mono l₂.hom).1
  rw [hfg, hab, Category.assoc f g, hg, ← Category.assoc f, hf, Category.assoc]

/-- Intersect two fppf covers to compare their transition readings on one refinement. -/
private def atlasSourceCommonCover {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    FppfCover.{u,u} T := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun _ => inferInstance }
  exact c.inter d

/-- The common refinement projects to the first original fppf cover. -/
private def atlasSourceCommonCoverFst {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (atlasSourceCommonCover c d).toPreZeroHypercover.Hom c.toPreZeroHypercover :=
  PreZeroHypercover.interFst _ _

/-- The common refinement projects to the second original fppf cover. -/
private def atlasSourceCommonCoverSnd {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (atlasSourceCommonCover c d).toPreZeroHypercover.Hom d.toPreZeroHypercover :=
  PreZeroHypercover.interSnd _ _

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T₀ T₁ T₂ : CoGrothendieck F}

/-- Original structural comparisons compose on a common test with all chart and pullback
frames retained. -/
private theorem structuralAlongIso_comp
    (s₀ : StackAtlasLocalLifts F x T₀) (s₁ : StackAtlasLocalLifts F x T₁)
    (s₂ : StackAtlasLocalLifts F x T₂) (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    [IsIso f.fiber] [IsIso g.fiber] [IsIso (f ≫ g).fiber]
    {Y : Scheme.{u}} (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base) (q₂ : Y ⟶ T₂.base)
    (hf : q₀ ≫ f.base = q₁) (hg : q₁ ≫ g.base = q₂) (hfg : q₀ ≫ (f ≫ g).base = q₂)
    (i₀ : s₀.cover.I₀) (a₀ : Y ⟶ s₀.cover.X i₀) (ha₀ : a₀ ≫ s₀.cover.f i₀ = q₀)
    (i₁ : s₁.cover.I₀) (a₁ : Y ⟶ s₁.cover.X i₁) (ha₁ : a₁ ≫ s₁.cover.f i₁ = q₁)
    (i₂ : s₂.cover.I₀) (a₂ : Y ⟶ s₂.cover.X i₂) (ha₂ : a₂ ≫ s₂.cover.f i₂ = q₂)
    (r₀ r₁ r₂ : Y ⟶ X) (hr₀ : a₀ ≫ s₀.leg i₀ = r₀)
    (hr₁ : a₁ ≫ s₁.leg i₁ = r₁) (hr₂ : a₂ ≫ s₂.leg i₂ = r₂) :
    (s₂.structuralAlongIso s₀ (f ≫ g) q₀ q₂ hfg i₂ a₂ ha₂ i₀ a₀ ha₀ r₀ r₂ hr₀ hr₂).hom =
      (s₁.structuralAlongIso s₀ f q₀ q₁ hf i₁ a₁ ha₁ i₀ a₀ ha₀ r₀ r₁ hr₀ hr₁).hom ≫
      (s₂.structuralAlongIso s₁ g q₁ q₂ hg i₂ a₂ ha₂ i₁ a₁ ha₁ r₁ r₂ hr₁ hr₂).hom := by
  dsimp only [structuralAlongIso, Iso.trans_hom, Iso.symm_hom]
  rw [stackPullFiberIso_comp f g q₀ q₁ q₂ hf hg hfg]
  simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- A refinement of the three lift covers detects composition of descended arrows through
their original action readings. -/
private theorem comparisonAlongArrow_comp_of_cover
    (s₀ : StackAtlasLocalLifts F x T₀) (s₁ : StackAtlasLocalLifts F x T₁)
    (s₂ : StackAtlasLocalLifts F x T₂) (A : StackAtlasModuleAction F x)
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    [IsIso f.fiber] [IsIso g.fiber] [IsIso (f ≫ g).fiber]
    (cover : FppfCover.{u,u} T₀.base)
    (r₀ : cover.toPreZeroHypercover.Hom s₀.cover.toPreZeroHypercover)
    (r₁ : cover.toPreZeroHypercover.Hom (s₁.cover.pullback₁ f.base).toPreZeroHypercover)
    (r₂ : cover.toPreZeroHypercover.Hom (s₂.cover.pullback₁ (f ≫ g).base).toPreZeroHypercover) :
    s₂.comparisonAlongArrow s₀ A (f ≫ g) =
      s₁.comparisonAlongArrow s₀ A f ≫ s₂.comparisonAlongArrow s₁ A g := by
  apply atlasGrothModuleHom_ext_to cover (s₂.comparisonAlongArrow s₀ A (f ≫ g))
    (s₁.comparisonAlongArrow s₀ A f ≫ s₂.comparisonAlongArrow s₁ A g) rfl
    (fun z => cover.f z ≫ (f ≫ g).base) (fun z => rfl) (fun z => rfl)
  intro z
  let q₀ := cover.f z
  let q₁ := q₀ ≫ f.base
  let q₂ := q₀ ≫ (f ≫ g).base
  have hf : q₀ ≫ f.base = q₁ := rfl
  have hg : q₁ ≫ g.base = q₂ := Category.assoc _ _ _
  have hfg : q₀ ≫ (f ≫ g).base = q₂ := rfl
  let a₀ := r₀.h₀ z
  let a₁ := r₁.h₀ z ≫ s₁.cover.pullbackHom f.base (r₁.s₀ z)
  let a₂ := r₂.h₀ z ≫ s₂.cover.pullbackHom (f ≫ g).base (r₂.s₀ z)
  have ha₀ : a₀ ≫ s₀.cover.f (r₀.s₀ z) = q₀ := r₀.w₀ z
  have ha₁ : a₁ ≫ s₁.cover.f (r₁.s₀ z) = q₁ := by
    dsimp only [a₁, q₁, q₀]
    rw [Category.assoc, s₁.cover.pullbackHom_map, ← Category.assoc, r₁.w₀ z]
  have ha₂ : a₂ ≫ s₂.cover.f (r₂.s₀ z) = q₂ := by
    dsimp only [a₂, q₂, q₀]
    rw [Category.assoc, s₂.cover.pullbackHom_map, ← Category.assoc, r₂.w₀ z]
  let p₀ := a₀ ≫ s₀.leg (r₀.s₀ z)
  let p₁ := a₁ ≫ s₁.leg (r₁.s₀ z)
  let p₂ := a₂ ≫ s₂.leg (r₂.s₀ z)
  have hF := s₁.comparisonAlongArrow_linearTest s₀ A f q₀ q₁ hf
    (r₁.s₀ z) a₁ ha₁ (r₀.s₀ z) a₀ ha₀ p₀ p₁ rfl rfl
  have hG := s₂.comparisonAlongArrow_linearTest s₁ A g q₁ q₂ hg
    (r₂.s₀ z) a₂ ha₂ (r₁.s₀ z) a₁ ha₁ p₁ p₂ rfl rfl
  have hFG := s₂.comparisonAlongArrow_linearTest s₀ A (f ≫ g) q₀ q₂ hfg
    (r₂.s₀ z) a₂ ha₂ (r₀.s₀ z) a₀ ha₀ p₀ p₂ rfl rfl
  have hδ := structuralAlongIso_comp s₀ s₁ s₂ f g q₀ q₁ q₂ hf hg hfg
    (r₀.s₀ z) a₀ ha₀ (r₁.s₀ z) a₁ ha₁ (r₂.s₀ z) a₂ ha₂ p₀ p₁ p₂ rfl rfl rfl
  have hA := (congrArg (A.hom p₀ p₂) hδ).trans (A.hom_comp p₀ p₁ p₂ _ _).symm
  have he := atlasReading_comp _ _ _
    (s₀.linearTestIsoAt A q₀ (r₀.s₀ z) a₀ ha₀ p₀ rfl)
    (s₁.linearTestIsoAt A q₁ (r₁.s₀ z) a₁ ha₁ p₁ rfl)
    (s₂.linearTestIsoAt A q₂ (r₂.s₀ z) a₂ ha₂ p₂ rfl) _ _ _ hF hG hFG hA
  have hc := stackPullFiber_comp (s₁.comparisonAlongArrow s₀ A f)
    (s₂.comparisonAlongArrow s₁ A g) q₀ q₁ q₂ hf hg hfg
  have hfinal := he.trans hc.symm
  with_reducible exact hfinal

/-- The actual structural source arrows compose by the original groupoid
cocycle, verified on a genuine common fppf refinement. -/
theorem comparisonAlongArrow_comp
    (s₀ : StackAtlasLocalLifts F x T₀) (s₁ : StackAtlasLocalLifts F x T₁)
    (s₂ : StackAtlasLocalLifts F x T₂) (A : StackAtlasModuleAction F x)
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    [IsIso f.fiber] [IsIso g.fiber] [IsIso (f ≫ g).fiber] :
    s₂.comparisonAlongArrow s₀ A (f ≫ g) =
      s₁.comparisonAlongArrow s₀ A f ≫ s₂.comparisonAlongArrow s₁ A g := by
  let c₁ := s₁.cover.pullback₁ f.base
  let c₂ := s₂.cover.pullback₁ (f ≫ g).base
  let c := atlasSourceCommonCover s₀.cover c₁
  let d := atlasSourceCommonCover c c₂
  exact comparisonAlongArrow_comp_of_cover s₀ s₁ s₂ A f g d
    ((atlasSourceCommonCoverFst c c₂).comp (atlasSourceCommonCoverFst s₀.cover c₁))
    ((atlasSourceCommonCoverFst c c₂).comp (atlasSourceCommonCoverSnd s₀.cover c₁))
    (atlasSourceCommonCoverSnd c c₂)

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
