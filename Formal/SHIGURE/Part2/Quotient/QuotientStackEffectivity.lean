import Formal.SHIGURE.Part2.Quotient.TorsorDescentEffectivity
import Formal.SHIGURE.Part2.Quotient.TorsorActionsGluing

/-! # The affine-group quotient stack

Effective descent on the actual affine torsor refinement is transported
to the original covering family by the quotient prestack's fully faithful
refinement functor. The final stack statement retains only affineness
of the original acting group scheme.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
universe u v

/-- Identity-base refinement retains the original comparison, before
specializing the abstract pseudofunctor to native quotient actions. -/
private def quotientIdentityRefinementComparison
    {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {T : C} {I K : Type*} {U : I → C} {V : K → C}
    {f : ∀ i, U i ⟶ T} {g : ∀ k, V k ⟶ T}
    {α : K → I} {p : ∀ k, V k ⟶ U (α k)}
    (w : ∀ k, p k ≫ f (α k) = g k ≫ 𝟙 T) :
    F.toDescentData f ⋙ Pseudofunctor.DescentData.pullFunctor F w ≅
      F.toDescentData g :=
  Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F w ≪≫
    Functor.isoWhiskerRight (Cat.Hom.toNatIso (F.mapId _)) _ ≪≫ Functor.leftUnitor _

/-- The categorical preimage construction is checked with independent
categories before supplying native quotient descent functors. -/
private def quotientPreimageIsoOfComparison
    {C D E : Type*} [Category C] [Category D] [Category E]
    (L : C ⥤ D) (R : C ⥤ E) (H : D ⥤ E) (ff : H.FullyFaithful)
    (comparison : L ⋙ H ≅ R) (M : C) (N : D) (e : R.obj M ≅ H.obj N) :
    L.obj M ≅ N :=
  ff.preimageIso (comparison.app M ≪≫ e)

/-- An effective datum on the actual affine torsor refinement gives
an effective datum on its original covering family by prestack descent. -/
def quotientDescentIsoOfAffineRefinement
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom]
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f)
    (P : QuotientObject action T)
    (e : ((quotientPseudofunctor action).toDescentData
      (quotientAffineRefinementCover action cover D).f).obj P ≅
        quotientAffineRefinementData action cover D) :
    ((quotientPseudofunctor action).toDescentData cover.f).obj P ≅ D := by
  let F := quotientPseudofunctor action
  letI : F.IsPrestack SchemeDescent.fppfTopology := quotientPseudofunctor_isPrestack action
  let E := quotientAffineRefinementCover action cover D
  let p := fun i : E.I₀ => (quotientAffineLocalCover action cover D i.1).f i.2
  have w : ∀ i : E.I₀, p i ≫ cover.f i.1 = E.f i ≫ 𝟙 T :=
    fun i => (Category.comp_id _).symm
  let H := Pseudofunctor.DescentData.pullFunctor F w
  have factor : ∀ i : E.I₀, p i ≫ cover.f i.1 = E.f i := fun _ => rfl
  let ff : H.FullyFaithful := Pseudofunctor.DescentData.fullyFaithfulPullFunctor F
    (J := SchemeDescent.fppfTopology) factor (SchemeDescent.fppfCover_sieve_mem E)
  exact quotientPreimageIsoOfComparison (F.toDescentData cover.f) (F.toDescentData E.f)
    H ff (quotientIdentityRefinementComparison F w) P D e


/-- Original total-space charts supply the overlap condition for the
ordinary counit, after identifying the constructed actual total schemes. -/
def QuotientTotalGeometry.descentIsoOfLocalQuotientIsos
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {cover : SchemeDescent.FppfCover.{u,v} T}
    {D : (quotientPseudofunctor action).DescentData cover.f}
    (Q : QuotientTotalGeometry action cover D) (P : QuotientObject action T)
    (e : ∀ i, P.baseChange (cover.f i) ≅ D.obj i)
    (totalIso : P.torsor.total.left ≅ Q.total.left)
    (normal : ∀ i, (e i).inv.iso.iso.hom.left ≫
      pullback.fst P.torsor.total.hom (cover.f i) ≫ totalIso.hom = Q.chart i) :
    ((quotientPseudofunctor action).toDescentData cover.f).obj P ≅ D :=
  quotientDescentIsoOfLocalQuotientIsos cover D P e (by
    intro U q i j p r hp hr
    apply (cancel_mono totalIso.hom).1
    simpa only [Category.assoc, normal] using Q.transition q p r hp hr)


/-- The original geometric charts construct the ordinary effective
quotient descent counit, using the native glued action and local torsor isomorphisms. -/
def QuotientTotalGeometry.descentIso
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {cover : SchemeDescent.FppfCover.{u,v} T}
    {D : (quotientPseudofunctor action).DescentData cover.f}
    (Q : QuotientTotalGeometry action cover D) :
    ((quotientPseudofunctor action).toDescentData cover.f).obj Q.globalObject ≅ D :=
  Q.descentIsoOfLocalQuotientIsos Q.globalObject Q.localIso (Iso.refl _) (by
    intro i
    simpa only [Iso.refl_hom, Category.comp_id] using Q.localIso_inv_fst i)

/-- The actual global quotient is constructed from the original datum,
the actual affine torsor refinement, and effective algebra descent. -/
def quotientAffineDescendedObject
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom]
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f) :
    QuotientObject action T :=
  (quotientAffineTotalGeometry action cover D).globalObject

/-- The constructed actual global quotient recovers the complete
original descent datum, including all original local torsors and morphisms. -/
def quotientAffineDescendedComparisonIso
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom]
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f) :
    ((quotientPseudofunctor action).toDescentData cover.f).obj
        (quotientAffineDescendedObject action cover D) ≅ D :=
  quotientDescentIsoOfAffineRefinement action cover D
    (quotientAffineDescendedObject action cover D)
    (quotientAffineTotalGeometry action cover D).descentIso

/-- Every ordinary quotient descent datum is effective for an affine
group scheme over an arbitrary coefficient base. -/
theorem quotientFppfComparison_essSurj_of_affine_group
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom]
    (cover : SchemeDescent.FppfCover.{u,v} T) :
    ((quotientPseudofunctor action).toDescentData cover.f).EssSurj where
  mem_essImage D := ⟨quotientAffineDescendedObject action cover D,
    ⟨quotientAffineDescendedComparisonIso action cover D⟩⟩

/-- Actual torsors, equivariant maps, and all compatible morphisms have
effective fppf descent over every test scheme. -/
theorem quotientFppfComparison_isEquivalence_of_affine_group
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom]
    (cover : SchemeDescent.FppfCover.{u,v} T) :
    ((quotientPseudofunctor action).toDescentData cover.f).IsEquivalence := by
  let ff := quotientFppfComparison_fullyFaithful action cover
  exact ⟨ff.faithful, ff.full, quotientFppfComparison_essSurj_of_affine_group action cover⟩

/-- The generic affine-group quotient pseudofunctor is an fppf stack.
The only geometric hypothesis is affineness of the original group projection. -/
theorem quotientPseudofunctor_isStack_of_affine_group
    {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) [IsAffineHom G.X.hom] :
    (quotientPseudofunctor action).IsStack SchemeDescent.fppfTopology := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun Z => inferInstanceAs (LocallyOfFinitePresentation (𝟙 Z)) }
  apply Pseudofunctor.IsStack.of_precoverage
    (J := Scheme.precoverage SchemeDescent.FppfComponent)
  intro T R hR
  let cover : SchemeDescent.FppfCover.{u,u+1} T :=
    ⟨R.preZeroHypercover, R.presieve₀_preZeroHypercover.symm ▸ hR⟩
  have eq : cover.presieve₀ = R := R.presieve₀_preZeroHypercover
  rw [← eq]
  exact ((quotientPseudofunctor action).isStackFor_ofArrows_iff cover.f).2
    (quotientFppfComparison_isEquivalence_of_affine_group action cover)

end

end SHIGURE.StackGeometry
