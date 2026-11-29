import Formal.SHIGURE.Part2.Schemes.StackCartesianArrows
import Formal.SHIGURE.Part2.Quotient.StackGeometry

/-! # Actual structural arrows after arbitrary test-scheme pullback -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
universe u

/-- The actual structural arrow on a common scheme after pullback.
The composite base arrow is identified by its given commuting equation. -/
def stackPullFiber {P : StackGeometry.SchemePF.{u}} {T₀ T₁ : CoGrothendieck P}
    (f : T₀ ⟶ T₁) {Y : Scheme.{u}} (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base)
    (h : q₀ ≫ f.base = q₁) :
    (P.map q₀.op.toLoc).toFunctor.obj T₀.fiber ⟶ (P.map q₁.op.toLoc).toFunctor.obj T₁.fiber :=
  (P.map q₀.op.toLoc).toFunctor.map f.fiber ≫
    (P.mapComp' f.base.op.toLoc q₀.op.toLoc q₁.op.toLoc
      (congrArg (fun r : Y ⟶ T₁.base => r.op.toLoc) h)).inv.toNatTrans.app T₁.fiber

/-- The pulled structural arrow is the actual vertical factor between
the two canonical Cartesian lifts. -/
theorem stackPullFiber_triangle {P : StackGeometry.SchemePF.{u}} {T₀ T₁ : CoGrothendieck P}
    (f : T₀ ⟶ T₁) {Y : Scheme.{u}} (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base)
    (h : q₀ ≫ f.base = q₁) :
    (CoGrothendieck.ι P Y).map (stackPullFiber f q₀ q₁ h) ≫ CoGrothendieck.cartesianLift T₁.fiber q₁ =
      CoGrothendieck.cartesianLift T₀.fiber q₀ ≫ f := by
  subst q₁
  rw [vertical_cartesianLift]
  refine CoGrothendieck.Hom.ext _ _ ?_ ?_
  · rfl
  · change stackPullFiber f q₀ (q₀ ≫ f.base) rfl =
      ((𝟙 _) ≫ (P.map q₀.op.toLoc).toFunctor.map f.fiber ≫
        (P.mapComp f.base.op.toLoc q₀.op.toLoc).inv.toNatTrans.app T₁.fiber) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    unfold stackPullFiber
    have hc : P.mapComp' f.base.op.toLoc q₀.op.toLoc (q₀ ≫ f.base).op.toLoc =
        P.mapComp f.base.op.toLoc q₀.op.toLoc :=
      P.mapComp'_eq_mapComp f.base.op.toLoc q₀.op.toLoc
    rw [hc]

/-- The original structural identity stays the identity on every test. -/
theorem stackPullFiber_id {P : StackGeometry.SchemePF.{u}} (T : CoGrothendieck P)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) :
    stackPullFiber (𝟙 T) q q (Category.comp_id q) = 𝟙 _ := by
  have h : (CoGrothendieck.ι P Y).map (stackPullFiber (𝟙 T) q q (Category.comp_id q)) ≫
      CoGrothendieck.cartesianLift T.fiber q =
    (CoGrothendieck.ι P Y).map (𝟙 ((P.map q.op.toLoc).toFunctor.obj T.fiber)) ≫
      CoGrothendieck.cartesianLift T.fiber q := by
    rw [stackPullFiber_triangle, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [vertical_cartesianLift, vertical_cartesianLift] at h
  have hf := CoGrothendieck.Hom.congr h
  simpa only [eqToHom_refl, Category.comp_id] using hf

/-- Composition of original structural arrows agrees after pullback to
any common scheme, using only actual Cartesian-lift factorization. -/
theorem stackPullFiber_comp {P : StackGeometry.SchemePF.{u}} {T₀ T₁ T₂ : CoGrothendieck P}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) {Y : Scheme.{u}}
    (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base) (q₂ : Y ⟶ T₂.base)
    (hf : q₀ ≫ f.base = q₁) (hg : q₁ ≫ g.base = q₂)
    (hfg : q₀ ≫ (f ≫ g).base = q₂) :
    stackPullFiber (f ≫ g) q₀ q₂ hfg =
      stackPullFiber f q₀ q₁ hf ≫ stackPullFiber g q₁ q₂ hg := by
  have h : (CoGrothendieck.ι P Y).map (stackPullFiber (f ≫ g) q₀ q₂ hfg) ≫
      CoGrothendieck.cartesianLift T₂.fiber q₂ =
    (CoGrothendieck.ι P Y).map
      (stackPullFiber f q₀ q₁ hf ≫ stackPullFiber g q₁ q₂ hg) ≫
      CoGrothendieck.cartesianLift T₂.fiber q₂ := by
    rw [stackPullFiber_triangle, CategoryTheory.Functor.map_comp, Category.assoc,
      stackPullFiber_triangle]
    conv_rhs => rw [← Category.assoc, stackPullFiber_triangle]
    exact (Category.assoc _ _ _).symm
  rw [vertical_cartesianLift, vertical_cartesianLift] at h
  have hh := CoGrothendieck.Hom.congr h
  simpa only [eqToHom_refl, Category.comp_id] using hh


/-- A genuine invertible structural comparison remains invertible on each
common test, by its actual pulled-back isomorphism. -/
def stackPullFiberIso {P : StackGeometry.SchemePF.{u}} {T₀ T₁ : CoGrothendieck P}
    (f : T₀ ⟶ T₁) [IsIso f.fiber] {Y : Scheme.{u}}
    (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base) (h : q₀ ≫ f.base = q₁) :
    (P.map q₀.op.toLoc).toFunctor.obj T₀.fiber ≅ (P.map q₁.op.toLoc).toFunctor.obj T₁.fiber :=
  (P.map q₀.op.toLoc).toFunctor.mapIso (asIso f.fiber) ≪≫
    ((Cat.Hom.toNatIso (P.mapComp' f.base.op.toLoc q₀.op.toLoc q₁.op.toLoc
      (congrArg (fun r : Y ⟶ T₁.base => r.op.toLoc) h))).app T₁.fiber).symm

/-- The pulled structural isomorphism retains the actual structural map. -/
theorem stackPullFiberIso_hom {P : StackGeometry.SchemePF.{u}} {T₀ T₁ : CoGrothendieck P}
    (f : T₀ ⟶ T₁) [IsIso f.fiber] {Y : Scheme.{u}}
    (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base) (h : q₀ ≫ f.base = q₁) :
    (stackPullFiberIso f q₀ q₁ h).hom = stackPullFiber f q₀ q₁ h := rfl

/-- Identity structural isomorphisms pull back to the identity. -/
theorem stackPullFiberIso_id {P : StackGeometry.SchemePF.{u}} (T : CoGrothendieck P)
    [IsIso ((𝟙 T : T ⟶ T).fiber)] {Y : Scheme.{u}} (q : Y ⟶ T.base) :
    stackPullFiberIso (𝟙 T) q q (Category.comp_id q) = Iso.refl _ := by
  apply Iso.ext
  simpa only [stackPullFiberIso_hom, Iso.refl_hom] using stackPullFiber_id T q

/-- Composition of structural isomorphisms is preserved on every common test. -/
theorem stackPullFiberIso_comp {P : StackGeometry.SchemePF.{u}} {T₀ T₁ T₂ : CoGrothendieck P}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) [IsIso f.fiber] [IsIso g.fiber] [IsIso (f ≫ g).fiber]
    {Y : Scheme.{u}} (q₀ : Y ⟶ T₀.base) (q₁ : Y ⟶ T₁.base) (q₂ : Y ⟶ T₂.base)
    (hf : q₀ ≫ f.base = q₁) (hg : q₁ ≫ g.base = q₂) (hfg : q₀ ≫ (f ≫ g).base = q₂) :
    stackPullFiberIso (f ≫ g) q₀ q₂ hfg =
      stackPullFiberIso f q₀ q₁ hf ≪≫ stackPullFiberIso g q₁ q₂ hg := by
  apply Iso.ext
  simpa only [stackPullFiberIso_hom, Iso.trans_hom] using stackPullFiber_comp f g q₀ q₁ q₂ hf hg hfg

end SHIGURE.SchemeDescent
