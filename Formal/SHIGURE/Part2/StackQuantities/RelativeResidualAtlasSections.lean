import Formal.SHIGURE.Part2.StackQuantities.RelativeOriginalModelSectionsNaturality
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityCoherence
import Formal.SHIGURE.Part2.Schemes.RelativeSpecOnStack

/-! # Original-model section comparison between valid atlases

Original models give the pointwise equivalence between the actual reconstructed
Law algebra sections. The comparison respects arbitrary scheme restriction,
structure arrows, and composition normalization. The final lemma reads
precomposition of the actual B.7 affine representatives on all over-tests.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualOnStack
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- Comparison through ordinary equivalences preserves two proved squares,
with all inverse cancellation performed before actual model data are inserted. -/
private theorem atlasEquivComparison_natural {M N S T U V : Type*}
    (e : M ≃ S) (f : N ≃ T) (d : M ≃ U) (g : N ≃ V)
    (r : M → N) (a : S → T) (b : U → V)
    (ha : ∀ m, f (r m) = a (e m)) (hb : ∀ m, g (r m) = b (d m)) (s : S) :
    (f.symm.trans g) (a s) = b ((e.symm.trans d) s) := by
  have back : f.symm (a s) = r (e.symm s) := by
    apply f.injective
    rw [Equiv.apply_symm_apply, ha, Equiv.apply_symm_apply]
  change g (f.symm (a s)) = b (d (e.symm s))
  rw [back]
  exact hb _

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)
    (atlas' : CommonSplittingAtlas P) (hA' : atlas'.IsValid)

/-- Restricting the original quantities preserves their independent Laws
by the actual original composition equation, before comparing sections. -/
private def atlasRestrictedModel {T T' : CoGrothendieck F}
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit) (f : T' ⟶ T)
    (q : OriginalModel P valid T hD) : OriginalModel P valid T' hD' := by
  refine ⟨restrictOriginalQuantities P valid f q.val, ?_⟩
  intro T'' g c d U hc hd
  simpa only [← restrictOriginalQuantities_comp] using q.property T'' (g ≫ f) c d U hc hd

/-- Two actual Law quotients have the same original model set as their
sections; no atlas comparison is an input to this equivalence. -/
def originalLawSectionsAtlasEquiv (T : CoGrothendieck F) :
    (originalLawAlgebra P valid atlas hA).sections T.fiber ≃
      (originalLawAlgebra P valid atlas' hA').sections T.fiber :=
  let hD := atlas.carriers_locallySplit P hA valid.1 T
  (originalModelLawSectionsEquiv P valid atlas hA T hD).symm.trans
    (originalModelLawSectionsEquiv P valid atlas' hA' T hD)

/-- The original-model comparison commutes with actual arbitrary scheme
restriction of the two reconstructed Law algebras. -/
theorem originalLawSectionsAtlasEquiv_restrict {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T))) (s : (originalLawAlgebra P valid atlas hA).sections b) :
    originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA' (CoGrothendieck.domainCartesianLift b f)
        ((originalLawAlgebra P valid atlas hA).restrictedSection f b s) =
      (originalLawAlgebra P valid atlas' hA').restrictedSection f b
        (originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA' (⟨T,b⟩ : CoGrothendieck F) s) := by
  let hD := atlas.carriers_locallySplit P hA valid.1 (⟨T,b⟩ : CoGrothendieck F)
  let hD' := atlas.carriers_locallySplit P hA valid.1 (CoGrothendieck.domainCartesianLift b f)
  exact atlasEquivComparison_natural
    (originalModelLawSectionsEquiv P valid atlas hA (⟨T,b⟩ : CoGrothendieck F) hD)
    (originalModelLawSectionsEquiv P valid atlas hA (CoGrothendieck.domainCartesianLift b f) hD')
    (originalModelLawSectionsEquiv P valid atlas' hA' (⟨T,b⟩ : CoGrothendieck F) hD)
    (originalModelLawSectionsEquiv P valid atlas' hA' (CoGrothendieck.domainCartesianLift b f) hD')
    (atlasRestrictedModel P valid hD' (CoGrothendieck.cartesianLift b f))
    ((originalLawAlgebra P valid atlas hA).restrictedSection f b)
    ((originalLawAlgebra P valid atlas' hA').restrictedSection f b)
    (fun q => originalModelLawSectionsEquiv_restrict P valid atlas hA f b q _ rfl)
    (fun q => originalModelLawSectionsEquiv_restrict P valid atlas' hA' f b q _ rfl) s

/-- The same original-model comparison respects every actual structure
arrow, with its genuine inverse restriction of the original quantities. -/
theorem originalLawSectionsAtlasEquiv_structure (T : Scheme.{u})
    {x y : F.obj (.mk (op T))} (h : x ⟶ y)
    (s : (originalLawAlgebra P valid atlas hA).sections x) :
    originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA' (⟨T,y⟩ : CoGrothendieck F)
        (((originalLawAlgebra P valid atlas hA).sectionsFunctor T).map h s) =
      ((originalLawAlgebra P valid atlas' hA').sectionsFunctor T).map h
        (originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA' (⟨T,x⟩ : CoGrothendieck F) s) := by
  letI := hA.2.1 T
  let hD := atlas.carriers_locallySplit P hA valid.1 (⟨T,x⟩ : CoGrothendieck F)
  let hD' := atlas.carriers_locallySplit P hA valid.1 (⟨T,y⟩ : CoGrothendieck F)
  exact atlasEquivComparison_natural
    (originalModelLawSectionsEquiv P valid atlas hA (⟨T,x⟩ : CoGrothendieck F) hD)
    (originalModelLawSectionsEquiv P valid atlas hA (⟨T,y⟩ : CoGrothendieck F) hD')
    (originalModelLawSectionsEquiv P valid atlas' hA' (⟨T,x⟩ : CoGrothendieck F) hD)
    (originalModelLawSectionsEquiv P valid atlas' hA' (⟨T,y⟩ : CoGrothendieck F) hD')
    (atlasRestrictedModel P valid hD' ((CoGrothendieck.ι F T).map (inv h)))
    (((originalLawAlgebra P valid atlas hA).sectionsFunctor T).map h)
    (((originalLawAlgebra P valid atlas' hA').sectionsFunctor T).map h)
    (fun q => originalModelLawSectionsEquiv_structure P valid atlas hA T h q _ rfl)
    (fun q => originalModelLawSectionsEquiv_structure P valid atlas' hA' T h q _ rfl) s

/-- The actual section normal form is proved for an arbitrary algebra,
so its use does not unfold either reconstructed Law quotient. -/
private theorem algebraNormalizedSection_eq (C : QuasiCoherentAlgebraOnStack F)
    {T Y Z : Scheme.{u}} (b : F.obj (.mk (op T)))
    (p : Y ⟶ T) (q : Z ⟶ Y) (r : Z ⟶ T) (equal : q ≫ p = r)
    (s : C.sections ((F.map p.op.toLoc).toFunctor.obj b)) :
    C.fiberwiseSections.normalizedSection b p q r equal s =
      (C.sectionsFunctor Z).map
        ((F.mapComp' p.op.toLoc q.op.toLoc r.op.toLoc
          (congrArg (fun f => f.op.toLoc) equal)).inv.toNatTrans.app b)
        (C.restrictedSection q _ s) := rfl

/-- The comparison commutes with the actual pseudofunctor composition
normalization on every pair of test-scheme maps. -/
theorem originalLawSectionsAtlasEquiv_normalized {T Y Z : Scheme.{u}}
    (b : F.obj (.mk (op T))) (p : Y ⟶ T) (q : Z ⟶ Y) (r : Z ⟶ T) (equal : q ≫ p = r)
    (s : (originalLawAlgebra P valid atlas hA).sections ((F.map p.op.toLoc).toFunctor.obj b)) :
    originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA' (CoGrothendieck.domainCartesianLift b r)
        ((originalLawAlgebra P valid atlas hA).fiberwiseSections.normalizedSection b p q r equal s) =
      (originalLawAlgebra P valid atlas' hA').fiberwiseSections.normalizedSection b p q r equal
        (originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA'
          (CoGrothendieck.domainCartesianLift b p) s) := by
  rw [algebraNormalizedSection_eq, algebraNormalizedSection_eq,
    originalLawSectionsAtlasEquiv_structure]
  exact congrArg
    (((originalLawAlgebra P valid atlas' hA').sectionsFunctor Z).map
      ((F.mapComp' p.op.toLoc q.op.toLoc r.op.toLoc
        (congrArg (fun f => f.op.toLoc) equal)).inv.toNatTrans.app b))
    (originalLawSectionsAtlasEquiv_restrict P valid atlas hA atlas' hA' q
      ((F.map p.op.toLoc).toFunctor.obj b) s)

/-- B.7 reads precomposition of every over-test morphism as the actual
normalized restriction of its original algebra section. -/
theorem algebraSectionsOnTestEquiv_precomp (C : QuasiCoherentAlgebraOnStack F)
    {T : Scheme.{u}} (b : F.obj (.mk (op T))) {Y Z : Over T}
    (a : Z ⟶ Y) (h : Y ⟶ Over.mk (C.algebra (⟨T,b⟩ : CoGrothendieck F)).projection) :
    C.sectionsOnTestEquiv Z.hom b (a ≫ h) =
      C.fiberwiseSections.normalizedSection b Y.hom a.left Z.hom (Over.w a)
        (C.sectionsOnTestEquiv Y.hom b h) := by
  apply (C.sectionsOnTestEquiv Z.hom b).symm.injective
  rw [Equiv.symm_apply_apply]
  have hn := (C.affineRepresentation b).naturality Y.hom a.left Z.hom (Over.w a)
    (C.sectionsOnTestEquiv Y.hom b h)
  have eta : (Over.homMk a.left (Over.w a) : Z ⟶ Y) = a := by ext; rfl
  dsimp only [QuasiCoherentAlgebraOnStack.affineRepresentation] at hn
  have hs := (C.sectionsOnTestEquiv Y.hom b).symm_apply_apply h
  exact (congrArg (fun k => k ≫ h) eta).symm.trans
    ((congrArg (fun v => (Over.homMk a.left (Over.w a) : Z ⟶ Y) ≫ v) hs).symm.trans hn.symm)


end SHIGURE.StackQuantities.ResidualOnStack
