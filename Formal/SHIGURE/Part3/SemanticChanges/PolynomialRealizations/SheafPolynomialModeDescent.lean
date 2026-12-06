import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeComparisonTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent

/-! # Original bounded polynomial descent inside the actual polynomial mode

Completed C2 effective descent supplies the original bounded inverse.
The original descent category, all its maps and its transition functions are
retained. Its original inverse is followed by the full bounded embedding.
The global mode is not restricted to bounded objects and no assertion of
unbounded/arbitrary-Law effectivity is made by this consumer.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section BoundedEmbedding

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)

/-- Whole bounded embedding commutes with actual scheme pullback on all
objects and all original linear maps, without flatness assumptions. -/
theorem boundedEmbedding_pullback (f : Y ⟶ X) :
    sheafPolynomialModelPullback (T := T) (n := rank) (d := d) f ⋙
        LocallyFreePolynomialModels.boundedEmbedding rank d =
      LocallyFreePolynomialModels.boundedEmbedding rank d ⋙
        LocallyFreePolynomialModels.pullbackFunctor f := by
  refine CategoryTheory.Functor.ext
    (fun A => (LocallyFreePolynomialModels.pullback_ofBounded f A).symm) ?_
  intro A B H
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [Functor.comp_map, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- The complete bounded identity iso is the actual mode identity iso under
the same whole-object comparison; both native inverses are preserved. -/
theorem boundedEmbedding_pullbackIdIso
    (A : SheafPolynomialModel X T rank d) :
    (LocallyFreePolynomialModels.boundedEmbedding rank d).mapIso A.pullbackIdIso =
      eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (𝟙 X) A).symm ≪≫
        (LocallyFreePolynomialModels.ofBounded A).pullbackIdIso := by
  apply Iso.ext
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom,
    eqToHom_refl, Category.id_comp]
  rfl

/-- The original native composition iso is the actual-mode composition
iso under the same bounded-object identifications, preserving its inverse
as a whole iso rather than replacing it by equality transport. -/
theorem boundedEmbedding_pullbackCompIso (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : SheafPolynomialModel X T rank d) :
    (LocallyFreePolynomialModels.boundedEmbedding rank d).mapIso (A.pullbackCompIso f g) =
      eqToIso (LocallyFreePolynomialModels.pullback_ofBounded g (A.pullback f)).symm ≪≫
        (LocallyFreePolynomialModels.pullbackFunctor g).mapIso
          (eqToIso (LocallyFreePolynomialModels.pullback_ofBounded f A)).symm ≪≫
        (LocallyFreePolynomialModels.ofBounded A).pullbackCompIso f g ≪≫
        eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (g ≫ f) A) := by
  apply Iso.ext
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    LocallyFreePolynomialModels.comp_onSort, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

end BoundedEmbedding

section OriginalEquationalDescent

variable {X : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) (cover : FppfCover.{u,v} X)

/-- The original equation theory fixes the native category's erased signature parameter. -/
local instance equationModeCategory (Y : Scheme.{u}) :
    Category (LocallyFreePolynomialModels Y (equationTheory E)) :=
  LocallyFreePolynomialModels.category (X := Y) (T := equationTheory E)

/-- Effective descent's original inverse lands in the actual unrestricted
mode through its full bounded embedding, retaining the original source
descent category exactly. -/
def polynomialDescentIntoMode :
    FppfPolynomialDescentData (equationTheory E) rank d cover ⥤
      LocallyFreePolynomialModels X (equationTheory E) :=
  (fppfPolynomialComparisonEquivalence E rank d cover).inverse ⋙
    LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := equationTheory E) rank d

/-- The original descent unit recovers each whole original bounded model
inside the unrestricted mode, with both maps of the original unit isomorphism. -/
def polynomialDescentModeUnitIso
    (A : SheafPolynomialModel X (equationTheory E) rank d) :
    LocallyFreePolynomialModels.ofBounded A ≅
      (polynomialDescentIntoMode E rank d cover).obj
        ((fppfPolynomialComparisonEquivalence E rank d cover).functor.obj A) :=
  (LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := equationTheory E) rank d).mapIso
    ((fppfPolynomialComparisonEquivalence E rank d cover).unitIso.app A)

/-- The same whole unit commutes with every original bounded Hom. Thus the
original descent inverse recovers noninvertible arrows as well as objects. -/
theorem polynomialDescentModeUnitIso_naturality
    {A B : SheafPolynomialModel X (equationTheory E) rank d} (H : A ⟶ B) :
    (LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := equationTheory E) rank d).map H ≫
        (polynomialDescentModeUnitIso E rank d cover B).hom =
      (polynomialDescentModeUnitIso E rank d cover A).hom ≫
        (polynomialDescentIntoMode E rank d cover).map
          ((fppfPolynomialComparisonEquivalence E rank d cover).functor.map H) := by
  have original := congrArg
    (fun h => (LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := equationTheory E) rank d).map h)
    ((fppfPolynomialComparisonEquivalence E rank d cover).unitIso.hom.naturality H)
  simpa only [CategoryTheory.Functor.map_comp, polynomialDescentModeUnitIso,
    CategoryTheory.Functor.mapIso_hom, polynomialDescentIntoMode,
    CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] using original

/-- Every original descent local component receives the full original
counit isomorphism, including all inverse primitive-preserving maps. -/
def polynomialDescentLocalCounit
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover) (r : cover.I₀) :
    ((fppfPolynomialComparisonEquivalence E rank d cover).inverse.obj D).pullback (cover.f r) ≅
      D.obj r where
  hom := ((fppfPolynomialComparisonEquivalence E rank d cover).counitIso.hom.app D).hom r
  inv := ((fppfPolynomialComparisonEquivalence E rank d cover).counitIso.inv.app D).hom r
  hom_inv_id := by
    exact congrArg (fun h => h.hom r)
      ((fppfPolynomialComparisonEquivalence E rank d cover).counitIso.hom_inv_id_app D)
  inv_hom_id := by
    exact congrArg (fun h => h.hom r)
      ((fppfPolynomialComparisonEquivalence E rank d cover).counitIso.inv_hom_id_app D)

/-- Pulling the actual descended mode object recovers each whole original
local model; its comparison is exactly the original counit at that member. -/
def polynomialDescentModeLocalIso
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover) (r : cover.I₀) :
    ((polynomialDescentIntoMode E rank d cover).obj D).pullback (cover.f r) ≅
      LocallyFreePolynomialModels.ofBounded (D.obj r) :=
  eqToIso (LocallyFreePolynomialModels.pullback_ofBounded (cover.f r)
    ((fppfPolynomialComparisonEquivalence E rank d cover).inverse.obj D)) ≪≫
      (LocallyFreePolynomialModels.boundedEmbedding (X := cover.X r) (T := equationTheory E) rank d).mapIso
        (polynomialDescentLocalCounit E rank d cover D r)

/-- The original transition square survives the actual bounded embedding on
every overlap test. No transition is replaced by a newly chosen one. -/
theorem polynomialDescentMode_original_transitions
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
    {Y : Scheme.{u}} (q : Y ⟶ X) {r s : cover.I₀}
    (p : Y ⟶ cover.X r) (t : Y ⟶ cover.X s)
    (hp : p ≫ cover.f r = q) (ht : t ≫ cover.f s = q) :
    (LocallyFreePolynomialModels.boundedEmbedding (X := Y) (T := equationTheory E) rank d).map
      ((sheafPolynomialModelPullback p).map
          (polynomialDescentLocalCounit E rank d cover D r).hom ≫ D.hom q p t hp ht) =
    (LocallyFreePolynomialModels.boundedEmbedding (X := Y) (T := equationTheory E) rank d).map
      ((((fppfPolynomialComparisonEquivalence E rank d cover).functor.obj
          ((fppfPolynomialComparisonEquivalence E rank d cover).inverse.obj D)).hom q p t hp ht) ≫
        (sheafPolynomialModelPullback t).map
          (polynomialDescentLocalCounit E rank d cover D s).hom) :=
  congrArg (fun h => (LocallyFreePolynomialModels.boundedEmbedding (X := Y) (T := equationTheory E) rank d).map h)
    (((fppfPolynomialComparisonEquivalence E rank d cover).counitIso.hom.app D).comm q p t hp ht)

/-- The same embedding consumes the original Zariski inverse and retains its
original descent category, including all noninvertible local maps. -/
def zariskiPolynomialDescentIntoMode (opens : Scheme.OpenCover.{v} X) :
    (sheafPolynomialModelsPseudofunctor (equationTheory E) rank d).DescentData opens.f ⥤
      LocallyFreePolynomialModels X (equationTheory E) :=
  (zariskiPolynomialComparisonEquivalence E rank d opens).inverse ⋙
    LocallyFreePolynomialModels.boundedEmbedding (X := X) (T := equationTheory E) rank d

end OriginalEquationalDescent

section OriginalMixedChanges

variable {sigS sigT : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  {IS IT : Type u} (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
  (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
  (i : Interpretation (equationTheory ES) (equationTheory ET))
  (L : ∀ r, SheafPolynomialChange i (DS.obj r) (DT.obj r))
  (compatible : PolynomialMixedCompatible ES ET m n dA dB cover DS DT i L)

local notation "A₀" => polynomialDescendedModel ES m dA cover DS
local notation "B₀" => polynomialDescendedModel ET n dB cover DT
local notation "H₀" => polynomialMixedDescendedChange ES ET m n dA dB cover DS DT i L compatible

/-- Original mixed descent produces the actual unrestricted mode Hom on
its generated endpoints. Its native readout is the original local map itself
between the actual endpoint test isos, including every translated graph. -/
theorem polynomialMixedDescendedChange_mode_native
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    (LocallyFreePolynomialModels.boundedChangeHomEquiv i A₀ B₀ H₀).toNativeModelHom
        Y (g ≫ cover.f r) ≫
        eqToHom ((LocallyFreePolynomialModels.ofBounded B₀).interpretationPullback_toModel
          i Y (g ≫ cover.f r)) =
      (polynomialMixedLocalTestIso ES m dA cover DS r Y g).hom ≫
        ((L r).toPrimitiveChange Y g).comparison.toModelHom ≫
          i.pullback.map (polynomialMixedLocalTestIso ET n dB cover DT r Y g).inv := by
  rw [LocallyFreePolynomialModels.boundedChangeHomEquiv_native]
  exact polynomialMixedDescendedChange_original_native ES ET m n dA dB cover DS DT i L compatible r Y g

end OriginalMixedChanges

section OriginalMixedComparisons

open SHIGURE.SemanticChanges

variable {sigS sigT sigS' sigT' : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  [IsEmpty sigS'.Rel] [IsEmpty sigS'.Partial] [IsEmpty sigT'.Rel] [IsEmpty sigT'.Partial]
  {IS IT IS' IT' : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (ES' : IS' → ActualPolynomialEquation sigS') (ET' : IT' → ActualPolynomialEquation sigT')
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (m' : sigS'.SortType → ℕ) (n' : sigT'.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  (dA' : SheafPolynomialDegreeBounds sigS') (dB' : SheafPolynomialDegreeBounds sigT')
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
  (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
  (DS' : FppfPolynomialDescentData (equationTheory ES') m' dA' cover)
  (DT' : FppfPolynomialDescentData (equationTheory ET') n' dB' cover)
  {a : Interpretation (equationTheory ES) (equationTheory ES')}
  {b : Interpretation (equationTheory ET) (equationTheory ET')}
  (i : Interpretation (equationTheory ES) (equationTheory ET))
  (j : Interpretation (equationTheory ES') (equationTheory ET'))
  (α : equationTheory ES ≅ equationTheory ES') (β : equationTheory ET ≅ equationTheory ET')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
  (L : ∀ r, SheafPolynomialChange i (DS.obj r) (DT.obj r))
  (M : ∀ r, SheafPolynomialChange j (DS'.obj r) (DT'.obj r))
  (compatibleL : PolynomialMixedCompatible ES ET m n dA dB cover DS DT i L)
  (compatibleM : PolynomialMixedCompatible ES' ET' m' n' dA' dB' cover DS' DT' j M)
  (C : ∀ r, SheafPolynomialChangeComparison α β ha hb (L r) (M r) q)
  (compatibleSource : PolynomialMixedCompatible ES ES' m m' dA dA' cover DS DS' a
    (fun r => (C r).val.1.toChange))
  (compatibleTarget : PolynomialMixedCompatible ET ET' n n' dB dB' cover DT DT' b
    (fun r => (C r).val.2.toChange))

local notation "A₀" => polynomialDescendedModel ES m dA cover DS
local notation "B₀" => polynomialDescendedModel ET n dB cover DT
local notation "A'₀" => polynomialDescendedModel ES' m' dA' cover DS'
local notation "B'₀" => polynomialDescendedModel ET' n' dB' cover DT'
local notation "H₀" => polynomialMixedDescendedChange ES ET m n dA dB cover DS DT i L compatibleL
local notation "K₀" => polynomialMixedDescendedChange ES' ET' m' n' dA' dB' cover DS' DT' j M compatibleM
local notation "c₀" => polynomialMixedDescendedComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
  cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget

/-- All original compatible α/β/q/κ local comparisons yield actual mode
comparisons of the generated global changes; neither endpoint effectivity
nor a finished global comparison is accepted as an input. -/
def polynomialMixedDescendedModeComparison :
    TotalComparison ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (boundedModeChange i A₀ B₀ H₀) (boundedModeChange j A'₀ B'₀ K₀) :=
  (c₀).toModeComparison α β ha hb H₀ K₀ q

/-- The original mixed descent comparison has a whole actual mode arrow
iso, preserving both endpoints and both inverse maps. -/
def polynomialMixedDescendedModeArrowIso :
    Arrow.mk (boundedModeChange i A₀ B₀ H₀) ≅ Arrow.mk (boundedModeChange j A'₀ B'₀ K₀) :=
  (polynomialMixedDescendedModeComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget).toArrowIso

/-- The actual mode's source endpoint recovers the whole original local
native iso between the generated counits, and therefore its original inverse. -/
theorem polynomialMixedDescendedMode_source_native
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    (LocallyFreePolynomialModels.evaluate Y (g ≫ cover.f r)).mapIso
        (endpointModeIsoEquiv a A₀ A'₀ (c₀).val.1) ≪≫
      eqToIso ((LocallyFreePolynomialModels.ofBounded A'₀).interpretationPullback_toModel
        a Y (g ≫ cover.f r)) =
      polynomialMixedLocalTestIso ES m dA cover DS r Y g ≪≫
        (C r).val.1.toNativeModelIso Y g ≪≫
          (a.pullback.mapIso (polynomialMixedLocalTestIso ES' m' dA' cover DS' r Y g)).symm := by
  rw [endpointModeIsoEquiv_native]
  exact polynomialMixedDescendedComparison_original_source_native ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget r Y g

/-- The independent target endpoint has the same whole native recovery;
no restriction to invertible state changes or identity sort maps is made. -/
theorem polynomialMixedDescendedMode_target_native
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    (LocallyFreePolynomialModels.evaluate Y (g ≫ cover.f r)).mapIso
        (endpointModeIsoEquiv b B₀ B'₀ (c₀).val.2) ≪≫
      eqToIso ((LocallyFreePolynomialModels.ofBounded B'₀).interpretationPullback_toModel
        b Y (g ≫ cover.f r)) =
      polynomialMixedLocalTestIso ET n dB cover DT r Y g ≪≫
        (C r).val.2.toNativeModelIso Y g ≪≫
          (b.pullback.mapIso (polynomialMixedLocalTestIso ET' n' dB' cover DT' r Y g)).symm := by
  rw [endpointModeIsoEquiv_native]
  exact polynomialMixedDescendedComparison_original_target_native ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget r Y g

end OriginalMixedComparisons
namespace FramedModeExamples

open SheafPolynomialQuadraticExamples SheafPolynomialComparisonExamples

/-- The existing independent nonlinear model and noninvertible collapse
supply a positive state square in the actual whole polynomial mode. -/
theorem collapse_modeSquare :
    (boundedModeComparisonData (Iso.refl ActualModelExamples.theory)
      (Iso.refl ActualModelExamples.theory) rfl rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint)).StateSquare
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel collapseChange)
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel collapseChange) (ObjectProperty.hom_ext _ rfl) :=
  (boundedModeComparison_stateSquare_iff _ _ rfl rfl collapseChange collapseChange rfl _).2
    collapse_rawComparisonSquare

/-- The same original endpoints reject collapse versus identity in the
actual whole mode; the original unit point witnesses the failed square. -/
theorem collapse_identity_not_modeSquare :
    ¬ (boundedModeComparisonData (Iso.refl ActualModelExamples.theory)
      (Iso.refl ActualModelExamples.theory) rfl rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint)).StateSquare
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel collapseChange)
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel quadraticIdentityChange) (ObjectProperty.hom_ext _ rfl) := by
  intro square
  exact collapse_identity_not_rawComparisonSquare
    ((boundedModeComparison_stateSquare_iff _ _ rfl rfl collapseChange quadraticIdentityChange rfl _).1 square)

end FramedModeExamples



end SHIGURE.PolynomialRealizations
