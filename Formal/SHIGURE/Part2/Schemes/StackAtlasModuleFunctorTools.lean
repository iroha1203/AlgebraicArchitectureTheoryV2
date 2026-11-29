import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionDefinitions

/-! # Ordinary categorical tools for the constructed source functor -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Bicategory
universe u

/-- A structural module arrow is determined by its pulled fibers on an
actual fppf cover; no global source comparison is an input. -/
theorem atlasGrothModuleHom_ext
    {U V : CoGrothendieck quasiCoherentModulesPseudofunctor.{u}}
    (cover : FppfCover.{u,u} U.base) (a b : U ⟶ V) (hb : a.base = b.base)
    (h : ∀ i, stackPullFiber a (cover.f i) (cover.f i ≫ a.base) rfl =
      stackPullFiber b (cover.f i) (cover.f i ≫ a.base) (by rw [hb])) : a = b := by
  obtain ⟨a,α⟩ := a
  obtain ⟨b,β⟩ := b
  dsimp only at hb
  subst b
  have he : α = β := by
    apply atlasFppfModule_hom_ext cover
    intro i
    have hi := h i
    change (quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.map α ≫
        (quasiCoherentModulesPseudofunctor.mapComp' a.op.toLoc (cover.f i).op.toLoc
          (cover.f i ≫ a).op.toLoc).inv.toNatTrans.app V.fiber =
      (quasiCoherentModulesPseudofunctor.map (cover.f i).op.toLoc).toFunctor.map β ≫
        (quasiCoherentModulesPseudofunctor.mapComp' a.op.toLoc (cover.f i).op.toLoc
          (cover.f i ≫ a).op.toLoc).inv.toNatTrans.app V.fiber at hi
    exact (cancel_mono
      ((quasiCoherentModulesPseudofunctor.mapComp' a.op.toLoc (cover.f i).op.toLoc
        (cover.f i ≫ a).op.toLoc).inv.toNatTrans.app V.fiber)).1 hi
  cases he
  rfl

/-- Inverse comparison readings follow from the same ordinary square. -/
theorem atlasInverseLinearReading {C : Type*} [Category C]
    {A B A' L L' : C} (d : A ≅ B) (c : A ≅ A')
    (l : B ≅ L) (l' : A' ≅ L') (v : L' ≅ L)
    (h : d.hom ≫ l.hom = c.hom ≫ l'.hom ≫ v.hom) :
    (d.inv ≫ c.hom) ≫ l'.hom = l.hom ≫ v.inv := by
  apply (cancel_epi d.hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Equality of inverse maps determines the original isomorphism maps. -/
theorem atlasIso_hom_of_inv_eq {C : Type*} [Category C]
    {A B : C} (e d : A ≅ B) (h : e.inv = d.inv) : e.hom = d.hom :=
  congrArg Iso.inv (show e.symm = d.symm from Iso.ext h)

/-- Inversion of a genuine three-stage comparison uses only ordinary
isomorphisms and their composition law. -/
theorem atlasIso_hom_of_inv_triple {C : Type*} [Category C]
    {A B C' D : C} (e : A ≅ D) (f : B ≅ D) (b : C' ≅ B) (c : A ≅ C')
    (h : e.inv = f.inv ≫ b.inv ≫ c.inv) :
    e.hom = c.hom ≫ b.hom ≫ f.hom := by
  apply (cancel_epi e.inv).1
  rw [e.inv_hom_id, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The canonical inclusion of actual quasi-coherent modules into the
native module pseudofunctor. The closure proof is supplied by actual pullback. -/
def atlasQuasiCoherentModulesInclusion :
    StrongTrans quasiCoherentModulesPseudofunctor.{u}
      (Scheme.Modules.pseudofunctor.comp Adj.forget₁) := by
  letI : quasiCoherentModulesProperty.{u}.IsClosedUnderMapObj :=
    { map_obj h f := IsQuasiCoherentModule.pullback (f := f.as.unop) h }
  exact quasiCoherentModulesProperty.ι

/-- The canonical inclusion induces an actual functor of total categories. -/
def atlasQuasiCoherentModulesInclusionGroth :
    CoGrothendieck quasiCoherentModulesPseudofunctor.{u} ⥤
      CoGrothendieck (Scheme.Modules.pseudofunctor.comp Adj.forget₁) :=
  CoGrothendieck.map atlasQuasiCoherentModulesInclusion

/-- Its fiber map is the native underlying module map. -/
theorem atlasQuasiCoherentModulesInclusionGroth_fiber
    {U V : CoGrothendieck quasiCoherentModulesPseudofunctor.{u}} (f : U ⟶ V) :
    (atlasQuasiCoherentModulesInclusionGroth.map f).fiber = (ObjectProperty.ι _).map f.fiber := by
  change (ObjectProperty.ι _).map f.fiber ≫ 𝟙 _ = _
  exact Category.comp_id _

end SHIGURE.SchemeDescent
