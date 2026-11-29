import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackLinearReadout

/-! # Primitive component formulas for pullback descent comparisons -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent module sheaves supplies the descent and
pullback comparisons below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The forward component of three composed descent isomorphisms is the composite of their three
forward components in the same order. -/
private theorem atlasDatumIsoChain_component {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {D₀ D₁ D₂ D₃ : P.DescentData f} (a : D₀ ≅ D₁) (b : D₁ ≅ D₂)
    (c : D₂ ≅ D₃) (i : ι) :
    (a ≪≫ b ≪≫ c).hom.hom i = a.hom.hom i ≫ b.hom.hom i ≫ c.hom.hom i := by
  simp only [Iso.trans_hom, Pseudofunctor.DescentData.comp_hom]

/-- The inverse descent/base-change comparison has the forward commutative-square pseudofunctor
comparison as its component on each pulled chart. -/
private theorem atlasComparisonBaseChange_component {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    (M : P.obj (.mk (op S))) (i : ι) :
    ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso P (α := id) w).symm.app M).hom.hom i =
      (P.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M := rfl

/-- Pulling back an isomorphism of descent data pulls back its component along the corresponding
chart projection. -/
private theorem atlasPullDatumIso_component {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {D E : P.DescentData f} (e : D ≅ E) (i : ι) :
    ((Pseudofunctor.DescentData.pullFunctor P (α := id) w).mapIso e).hom.hom i =
      (P.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) := rfl

/-- The chain formula is proved before any specific module pseudofunctor
or particular descent object is substituted. -/
theorem atlasPullbackIsoChain_component {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : P.obj (.mk (op S))} {D : P.DescentData f} {E : P.DescentData g}
    (e : (P.toDescentData f).obj M ≅ D)
    (k : (Pseudofunctor.DescentData.pullFunctor P (α := id) w).obj D ≅ E) (i : ι) :
    ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso P (α := id) w).symm.app M ≪≫
      (Pseudofunctor.DescentData.pullFunctor P (α := id) w).mapIso e ≪≫ k).hom.hom i =
      (P.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
        (P.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫ k.hom.hom i := by
  rw [atlasDatumIsoChain_component, atlasComparisonBaseChange_component,
    atlasPullDatumIso_component]

/-- Specialization to fppf covers uses the abstract primitive formulas,
without proving the concrete quasi-coherent datum equality by reflexivity. -/
theorem atlasFppfPullbackComparison_component {T Y : Scheme.{u}}
    (C : FppfCover.{u,u} T) (f : Y ⟶ T) (M : Q.obj (.mk (op T)))
    {D : FppfModuleDescentData C} {E : FppfModuleDescentData (C.pullback₁ f)}
    (e : (fppfModuleComparison C).obj M ≅ D)
    (k : (fppfDescentBaseChange C f).obj D ≅ E) (i : C.I₀) :
    ((fppfComparisonBaseChange C f).symm.app M ≪≫
      (fppfDescentBaseChange C f).mapIso e ≪≫ k).hom.hom i =
      (Q.isoMapOfCommSq (CommSq.mk (C.pullbackHom_map f i)).op.toLoc).hom.toNatTrans.app M ≫
        (Q.map (C.pullbackHom f i).op.toLoc).toFunctor.map (e.hom.hom i) ≫ k.hom.hom i :=
  atlasPullbackIsoChain_component Q (C.pullbackHom_map f) e k i

end SHIGURE.SchemeDescent
