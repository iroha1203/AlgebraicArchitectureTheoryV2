import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationDegreeTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationFramedDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialOperationDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFppfReflection
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialLocalFreeCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples

/-! # Reflection of the original independent degree test from an fppf cover

Completed C2 coefficient descent supplies the local-to-global operation.
The descended operation is compared to the originally supplied independent
operation on every test by actual fppf module-point separation. The original
operation, rather than a chosen recovered image, receives the conclusion.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies

variable {X Y Z : Scheme.{u}}

/-- Original semantic pullback supplies the compatibility needed by coefficient
descent; no overlap or compatibility certificate is assumed for this family. -/
theorem polynomialOperationAtComposite_pullback (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (hq : g ≫ f = q) (E F : X.Modules) (η : SheafNaturalMap E F) :
    polynomialOperationAtComposite f g q hq E F (η.pullback f) = η.pullback q := by
  subst q
  simp only [polynomialOperationAtComposite, moduleCompositionIso,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.trans_hom,
    Iso.trans_inv]
  apply SheafNaturalMap.ext
  intro T h x
  change ((η.pullback f).pullback g).app T h
      (x ≫ (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).inv.app E)) ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app F) =
    (η.pullback (g ≫ f)).app T h x
  rw [SheafNaturalMap.pullback_comp_app]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Read a pullback equality at an abstract composite test, cancelling
only the native input and output module-composition isomorphisms. Keeping
f and h abstract avoids expanding any actual fppf fiber product here. -/
private theorem appAtComposite_eq_of_pullback_eq (f : Y ⟶ X)
    {T : Scheme.{u}} (h : T ⟶ Y) {E F : X.Modules}
    {η θ : SheafNaturalMap E F} (same : η.pullback f = θ.pullback f)
    (x : ModulePoint E (h ≫ f)) :
    η.app T (h ≫ f) x = θ.app T (h ≫ f) x := by
  let y : ModulePoint ((Scheme.Modules.pullback f).obj E) h :=
    x ≫ (Scheme.Modules.pullbackComp h f).inv.app E
  have localValue : (η.pullback f).app T h y = (θ.pullback f).app T h y :=
    congrArg (fun a : SheafNaturalMap ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) => a.app T h y) same
  have normalized := congrArg
    (fun z : ModulePoint ((Scheme.Modules.pullback f).obj F) h =>
      z ≫ (Scheme.Modules.pullbackComp h f).hom.app F) localValue
  simpa only [y, SheafNaturalMap.pullback_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id] using normalized

/-- Every original operation on every test is reflected from equal pulled
operations; only finite-locally-free output separation is used. -/
theorem SheafNaturalMap.eq_of_fppf_pullbacks {E F : X.Modules}
    (cover : FppfCover.{u,v} X) (hF : IsQuasiCoherentModule F)
    {η θ : SheafNaturalMap E F}
    (same : ∀ i, η.pullback (cover.f i) = θ.pullback (cover.f i)) : η = θ := by
  apply SheafNaturalMap.ext
  intro T g x
  apply modulePoint_eq_of_fppfTestPullbacks cover hF g
  intro i
  let t := fppfPolynomialTestMap cover g i
  rw [η.naturality_over t, θ.naturality_over t]
  exact appAtComposite_eq_of_pullback_eq (cover.f i) (cover.pullbackHom g i)
    (same i) (modulePointPullbackOver t E x)

/-- Proposition 7.9(4)'s local-to-global degree step for the original η.
Finite local freeness is inherited from the original model input and output;
actual pullback generates all overlap conditions internally. -/
theorem HasSheafDegreeLE.of_fppf_pullbacks {E F : X.Modules}
    (cover : FppfCover.{u,v} X) (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) (η : SheafNaturalMap E F)
    (bounded : ∀ i, HasSheafDegreeLE _ _ d (η.pullback (cover.f i))) :
    HasSheafDegreeLE E F d η := by
  obtain ⟨global, globalBounded, recovers⟩ :=
    exists_polynomialOperation_of_fppf cover E F hE hF d
      (fun i => η.pullback (cover.f i)) bounded (by
        intro T q i j p r hp hr
        rw [polynomialOperationAtComposite_pullback,
          polynomialOperationAtComposite_pullback])
  have original : global = η :=
    SheafNaturalMap.eq_of_fppf_pullbacks cover hF.quasiCoherent recovers
  rw [← original]
  exact globalBounded

/-- Input-coproduct degree reflection identifies bounds on actual pulled
primitives with bounds on pullbacks of the original independent primitives. -/
theorem SheafPolynomialStructure.HasDegreeBounds.of_fppf_pullbacks
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
    (A : SheafPolynomialStructure X sig) (hA : ∀ s, IsFiniteLocallyFreeModule (A.carrier s))
    (d : SheafPolynomialDegreeBounds sig) (cover : FppfCover.{u,v} X)
    (bounded : ∀ i, (A.pullback (cover.f i)).HasDegreeBounds d) : A.HasDegreeBounds d := by
  constructor
  · intro op
    have hE := polynomialInputModule_finiteLocallyFree A.carrier (sig.totalArity op).inputs hA
    apply HasSheafDegreeLE.of_fppf_pullbacks cover hE (hA _) (d.total op) (A.total op)
    intro i
    exact (HasSheafDegreeLE.precomp_iso_iff
      (PreservesCoproduct.iso (Scheme.Modules.pullback (cover.f i))
        (fun p : (Σ s, Var (sig.totalArity op).inputs s) => A.carrier p.1)).symm
      hE.pullback
      (polynomialInputModule_finiteLocallyFree _ _ (fun s => (hA s).pullback))
      (hA _).pullback (d.total op) ((A.total op).pullback (cover.f i))).1 ((bounded i).1 op)
  · intro q
    have hE := polynomialInputModule_finiteLocallyFree A.carrier (sig.quantityArity q).inputs hA
    apply HasSheafDegreeLE.of_fppf_pullbacks cover hE (hA _) (d.quantity q) (A.quantity q)
    intro i
    exact (HasSheafDegreeLE.precomp_iso_iff
      (PreservesCoproduct.iso (Scheme.Modules.pullback (cover.f i))
        (fun p : (Σ s, Var (sig.quantityArity q).inputs s) => A.carrier p.1)).symm
      hE.pullback
      (polynomialInputModule_finiteLocallyFree _ _ (fun s => (hA s).pullback))
      (hA _).pullback (d.quantity q) ((A.quantity q).pullback (cover.f i))).1 ((bounded i).2 q)

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Proposition 7.9(4)'s finite-target-sort structural sufficient condition.
The simultaneous affine frames and all local source bounds are generated
from the original target rank data. No source-sort finiteness is needed. -/
theorem SheafTranslationDegreeAt.of_termWeight [Finite T.signature.SortType]
    (i : Interpretation S T) (A : LocallyFreePolynomialModels X T)
    (dS : PrimitiveDegreeBounds S.signature) (dT : PrimitiveDegreeBounds T.signature)
    (bounded : A.str.HasDegreeBounds dT.toSheaf)
    (totals : ∀ f, dT.termWeight (i.translation.operation (.total f)) ≤ dS.total f)
    (quantities : ∀ q, dT.termWeight (i.translation.operation (.quantity q)) ≤ dS.quantity q) :
    SheafTranslationDegreeAt i A dS.toSheaf := by
  let C := finiteFamilyAffineFrameCover A.1 A.str.carrier A.2.property.1
  let cover : FppfCover.{u,u} X := C.openCover.changeProp (fun r => by
    letI : IsOpenImmersion (C.openCover.f r) := C.openCover.map_prop r
    exact ⟨inferInstanceAs (Flat (C.openCover.f r)),
      inferInstanceAs (LocallyOfFinitePresentation (C.openCover.f r))⟩)
  apply (A.interpretationPullback_hasDegreeBounds_iff i dS.toSheaf).1
  apply SheafPolynomialStructure.HasDegreeBounds.of_fppf_pullbacks
    (A.interpretationPullback i).str
    (fun s => ((A.interpretationPullback i).2.property.1 s).1) dS.toSheaf cover
  intro r
  letI : IsAffine (cover.X r) := by
    change IsAffine (Spec (C.X r))
    infer_instance
  have targetBounded := SheafPolynomialStructure.HasDegreeBounds.pullback (cover.f r)
    (fun t => (A.2.property.1 t).1) dT.toSheaf bounded
  have sourceBounded :=
    LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_of_affineFrame
      i (A.pullback (cover.f r)) dS dT targetBounded
      (finiteFamilyAffineFrame A.1 A.str.carrier A.2.property.1 r) totals quantities
  change (((A.interpretationPullback i).pullback (cover.f r)).str.HasDegreeBounds dS.toSheaf)
  rw [LocallyFreePolynomialModels.pullback_interpretation]
  exact sourceBounded

namespace SheafInterpretationExamples

/-- The existing nonlinear target's numerical degree data, copied at the
original primitive names for applying the structural sufficient theorem. -/
def quadraticPrimitiveBounds : PrimitiveDegreeBounds ActualModelExamples.signature :=
  ⟨fun f => match f with | .mix => 2 | .zero => 0 | .observe => 0, fun _ => 2⟩

/-- The generated-cover structural criterion applies to the existing actual
q(q(x)) model, whose exact degree-two failure was independently proved in
`unaryInterpretation_not_exact_two`. It introduces no new example model. -/
theorem unaryInterpretation_four_of_termWeight :
    SheafTranslationDegreeAt NaturalInterpretationDegreeExamples.interpretation quadratic (unaryBounds 4) := by
  letI : Fintype ActualModelExamples.SortName :=
    ⟨{.state, .parameter, .value}, by intro s; cases s <;> decide⟩
  letI : Finite ActualModelExamples.theory.signature.SortType := by
    change Finite ActualModelExamples.SortName
    infer_instance
  have boundsEq : (NaturalInterpretationDegreeExamples.degreeBounds 4).toSheaf = unaryBounds 4 := by
    apply SheafPolynomialDegreeBounds.ext
    · rfl
    · funext q
      exact isEmptyElim q
  rw [← boundsEq]
  apply SheafTranslationDegreeAt.of_termWeight NaturalInterpretationDegreeExamples.interpretation
    quadratic (NaturalInterpretationDegreeExamples.degreeBounds 4) quadraticPrimitiveBounds
  · exact SheafPolynomialQuadraticExamples.quadraticStructure_bounded
  · intro f
    cases f
    change quadraticPrimitiveBounds.termWeight NaturalInterpretationDegreeExamples.twiceQuantity ≤ 4
    decide
  · intro q
    exact isEmptyElim q

end SheafInterpretationExamples

end SHIGURE.PolynomialRealizations
