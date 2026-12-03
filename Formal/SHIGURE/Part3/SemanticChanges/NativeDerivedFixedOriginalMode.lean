import Formal.SHIGURE.Part3.SemanticChanges.DerivedFixedContextEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.NativeStageComparisonEquations

/-! # Original indexed comparisons of supported fixed Set models

The chosen native representatives supply the written term and formula
stages. Evaluating their equations uses the very same variable components
as the fixed Part I model action. Units and compositors are read at those
components by the original sort witnesses.
-/

universe j v

open CategoryTheory
open CategoryTheory.Bicategory

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)
variable (W : D.DerivedFixedRepresentatives) (U : D.SupportedFixedCtx W)
variable (M : Structure D.fixedSignature)

section Rules

variable {i k : J} (f : i ⟶ k)
variable (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)

/-- Use the actual five native stages of the selected original terms.
The observation component is the named map from the fixed structure. -/
def derivedOriginalEquations (H : D.SelectedSymbolValues U.val M f A B) : Prop :=
  (NativeCartesian.originalFormed B.model (D.selectedRepresentative U.val f)).stages.SixEquations
    (primitiveAt (NativeCartesian.rule _) A.model)
    (fun s => ↾(D.derivedStateValues W U M f A B H s))
    (D.selectedFixedNames U.val i).onSort
    (fun r => ↾(cast (D.derivedCarrierComparison W U M f A B
      ((D.selectedFixedNames U.val i).onSort r) ⟨r, rfl⟩)))

/-- The original equations and the fixed-model evaluator use the same H
at every source sort. -/
theorem derivedOriginalEquations_iff (H : D.SelectedSymbolValues U.val M f A B) :
    D.derivedOriginalEquations W U M f A B H ↔
      SetComparisonEquations (D.selectedRepresentative U.val f) A.model B.model
        (D.derivedStateValues W U M f A B H) := by
  unfold derivedOriginalEquations
  rw [NativeCartesian.original_stages_eq]
  apply NativeCartesian.nativeStageSixEquations_iff_setComparisonEquations
  intro r
  have atFixed : (D.selectedFixedNames U.val i).onSort r ∈
      Set.range (D.selectedFixedNames U.val i).onSort := ⟨r, rfl⟩
  have fixedFunction : D.derivedStateValues W U M f A B H ((D.selectedFixedNames U.val i).onSort r) =
      cast (D.derivedCarrierComparison W U M f A B
        ((D.selectedFixedNames U.val i).onSort r) atFixed) := by
    funext x
    unfold derivedStateValues
    rw [dif_pos atFixed]
  exact congrArg (fun g => ↾g) fixedFunction

/-- The independent variable functions satisfying the original equations. -/
abbrev DerivedOriginalSymbols :=
  {H : D.SelectedSymbolValues U.val M f A B // D.derivedOriginalEquations W U M f A B H}

/-- Change only the proof of admissibility. Both directions read the given H. -/
def derivedOriginalSymbolsEquiv :
    D.DerivedOriginalSymbols W U M f A B ≃ D.DerivedSymbols W U M f A B :=
  Equiv.subtypeEquivRight (D.derivedOriginalEquations_iff W U M f A B)

end Rules

/-- The original equations generate the full indexed Set mode on the actual
selected fixed model categories. -/
def derivedOriginalMode : PrimitiveTheoryMode (D.derivedFixedSemantics W U M) where
  Symbols f A B := D.DerivedOriginalSymbols W U M f A B
  evaluate f A B H := (D.derivedFixedPrimitiveMode W U M).evaluate f A B
    (D.derivedOriginalSymbolsEquiv W U M f A B H)
  recover f A B h := (D.derivedOriginalSymbolsEquiv W U M f A B).symm
    ((D.derivedFixedPrimitiveMode W U M).recover f A B h)
  evaluate_recover f A B h := by
    rw [Equiv.apply_symm_apply]
    exact (D.derivedFixedPrimitiveMode W U M).evaluate_recover f A B h
  recover_evaluate f A B H := by
    rw [(D.derivedFixedPrimitiveMode W U M).recover_evaluate, Equiv.symm_apply_apply]

/-- The actual fixed model morphism realizes the original variable functions
completed by their named fixed components. -/
theorem derivedOriginal_evaluate_component {i k : J} (f : i ⟶ k)
    (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)
    (H : D.DerivedOriginalSymbols W U M f A B)
    (s : (DeclarationContext.Selected.signature (U.val.val i)).SortType) :
    (FixedModel.Hom.modelHom ((D.derivedOriginalMode W U M).evaluate f A B H)).hom.onSort s =
      D.derivedStateValues W U M f A B H.val s := rfl

/-- The full quotient-indexed groupoid comes from the original equations. -/
def derivedOriginalEquivalence :
    (D.derivedOriginalMode W U M).Comparisons ≌ ChangeGroupoid (TotalCategory (D.derivedFixedSemantics W U M)) :=
  (D.derivedOriginalMode W U M).equivalence

/-- The original identity witness reads the chosen unit sort at the same name. -/
theorem selectedRepresentative_id_sort (X : D.Ctx) (i : J)
    (s : (DeclarationContext.Selected.signature (X.val i)).SortType) :
    (D.selectedRepresentative X (𝟙 i)).onSort s = s :=
  Subtype.ext (congrFun (D.identityWitness i).sortEq s.val)

private theorem unit_map_app (i : J) (A : D.SelectedFixedModels U.val i M) :
    ((D.derivedFixedSemantics W U M).mapId (.mk (Opposite.op i))).inv.toNatTrans.app A =
      eqToHom (congrArg (fun F : Cat.of (D.SelectedFixedModels U.val i M) ⟶
        Cat.of (D.SelectedFixedModels U.val i M) => F.toFunctor.obj A)
          ((D.derivedFixedTheoryFunctor W U M).map_id (Opposite.op i)).symm) := by
  simp only [derivedFixedSemantics, Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]

private theorem fixed_eqToHom_component {T : Theory} {K : Signature} {n : Subsignature K T.signature}
    {V : Structure K} {A B : FixedModel T n V} (same : A = B)
    (s : T.signature.SortType) (x : A.model.obj.carrier s) :
    (FixedModel.Hom.modelHom (eqToHom same)).hom.onSort s x =
      cast (congrArg (fun C : FixedModel T n V => C.model.obj.carrier s) same) x := by
  cases same
  rw [eqToHom_refl]
  rfl

/-- Read the identity symbols from the actual unit of the native theory action. -/
def derivedOriginalUnit (i : J) (A : D.SelectedFixedModels U.val i M) :
    D.DerivedOriginalSymbols W U M (𝟙 i) A A :=
  (D.derivedOriginalMode W U M).recover (𝟙 i) A A
    (((D.derivedFixedSemantics W U M).mapId (.mk (Opposite.op i))).inv.toNatTrans.app A)

/-- Reading the actual unit on an original carrier is the identity, with
the sort transport prescribed by the selected representative. -/
theorem derivedOriginalUnit_component (i : J) (A : D.SelectedFixedModels U.val i M)
    (s : (DeclarationContext.Selected.signature (U.val.val i)).SortType) (x : A.model.obj.carrier s) :
    D.derivedStateValues W U M (𝟙 i) A A (D.derivedOriginalUnit W U M i A).val s x =
      cast (congrArg A.model.obj.carrier (D.selectedRepresentative_id_sort U.val i s).symm) x := by
  let P := D.derivedOriginalMode W U M
  let η := ((D.derivedFixedSemantics W U M).mapId (.mk (Opposite.op i))).inv.toNatTrans.app A
  have read := congrArg (fun h : A ⟶ (D.derivedFixedPullback W U M (𝟙 i)).obj A =>
    (FixedModel.Hom.modelHom h).hom.onSort s x) (P.evaluate_recover (𝟙 i) A A η)
  change (FixedModel.Hom.modelHom (P.evaluate (𝟙 i) A A (P.recover (𝟙 i) A A η))).hom.onSort s x = _
  have unit := congrArg (fun h : A ⟶ (D.derivedFixedPullback W U M (𝟙 i)).obj A =>
    (FixedModel.Hom.modelHom h).hom.onSort s x) (D.unit_map_app W U M i A)
  let objectEq : A = (D.derivedFixedPullback W U M (𝟙 i)).obj A :=
    congrArg (fun F : Cat.of (D.SelectedFixedModels U.val i M) ⟶
      Cat.of (D.SelectedFixedModels U.val i M) => F.toFunctor.obj A)
      ((D.derivedFixedTheoryFunctor W U M).map_id (Opposite.op i)).symm
  have image := fixed_eqToHom_component (A := A) (B := (D.derivedFixedPullback W U M (𝟙 i)).obj A)
    objectEq s x
  exact read.trans (unit.trans image)

/-- The composite of the original symbols reads the two genuine state
components in succession. The selected composition witness gives the cast. -/
theorem derivedOriginal_comp_component {i k l : J} (f : i ⟶ k) (g : k ⟶ l)
    (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)
    (C : D.SelectedFixedModels U.val l M) (H : D.DerivedOriginalSymbols W U M f A B)
    (K : D.DerivedOriginalSymbols W U M g B C)
    (s : (DeclarationContext.Selected.signature (U.val.val i)).SortType) (x : A.model.obj.carrier s) :
    let P := D.derivedOriginalMode W U M
    let L := P.comp (A := (⟨i,A⟩ : TotalCategory (D.derivedFixedSemantics W U M)))
      (B := ⟨k,B⟩) (C := ⟨l,C⟩) f g H K
    cast (congrArg C.model.obj.carrier (D.selectedRepresentative_comp_sort U.val f g s))
      (D.derivedStateValues W U M (f ≫ g) A C L.val s x) =
    D.derivedStateValues W U M g B C K.val ((D.selectedRepresentative U.val f).onSort s)
      (D.derivedStateValues W U M f A B H.val s x) :=
  D.derivedFixedPrimitive_comp W U M f g A B C
    (D.derivedOriginalSymbolsEquiv W U M f A B H)
    (D.derivedOriginalSymbolsEquiv W U M g B C K) s x

/-- The raw composite of the completed original components, returned at
the chosen composite representative's carrier name. -/
def derivedOriginalComposeValues {i k l : J} (f : i ⟶ k) (g : k ⟶ l)
    (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)
    (C : D.SelectedFixedModels U.val l M) (H : D.DerivedOriginalSymbols W U M f A B)
    (K : D.DerivedOriginalSymbols W U M g B C) :
    SetComparisonValues (D.selectedRepresentative U.val (f ≫ g)) A.model C.model :=
  fun s x => cast (congrArg C.model.obj.carrier (D.selectedRepresentative_comp_sort U.val f g s).symm)
    (D.derivedStateValues W U M g B C K.val ((D.selectedRepresentative U.val f).onSort s)
      (D.derivedStateValues W U M f A B H.val s x))

private theorem evaluatedComposite_component {i k l : J} (f : i ⟶ k) (g : k ⟶ l)
    (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)
    (C : D.SelectedFixedModels U.val l M) (H : D.DerivedOriginalSymbols W U M f A B)
    (K : D.DerivedOriginalSymbols W U M g B C)
    (s : (DeclarationContext.Selected.signature (U.val.val i)).SortType) (x : A.model.obj.carrier s) :
    let P := D.derivedOriginalMode W U M
    (FixedModel.Hom.modelHom (P.evaluate f A B H ≫ (D.derivedFixedPullback W U M f).map
      (P.evaluate g B C K) ≫
      ((D.derivedFixedSemantics W U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C)).hom.onSort s x =
      D.derivedOriginalComposeValues W U M f g A B C H K s x := by
  let P := D.derivedOriginalMode W U M
  let L := P.comp (A := (⟨i,A⟩ : TotalCategory (D.derivedFixedSemantics W U M)))
    (B := ⟨k,B⟩) (C := ⟨l,C⟩) f g H K
  have evaluated := congrArg (fun h : A ⟶ (D.derivedFixedPullback W U M (f ≫ g)).obj C =>
    (FixedModel.Hom.modelHom h).hom.onSort s x)
    (P.evaluate_recover (f ≫ g) A C
      (P.evaluate f A B H ≫ (D.derivedFixedPullback W U M f).map (P.evaluate g B C K) ≫
        ((D.derivedFixedSemantics W U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C))
  change D.derivedStateValues W U M (f ≫ g) A C L.val s x = _ at evaluated
  refine evaluated.symm.trans ?_
  let back := congrArg C.model.obj.carrier (D.selectedRepresentative_comp_sort U.val f g s).symm
  have component := congrArg (cast back) (D.derivedOriginal_comp_component W U M f g A B C H K s x)
  simpa only [derivedOriginalComposeValues, back, cast_cast, cast_eq] using component

private theorem state_iff_components {i k : J} {f g : i ⟶ k}
    (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)
    (same : f = g) (h : A ⟶ (D.derivedFixedPullback W U M f).obj B)
    (h' : A ⟶ (D.derivedFixedPullback W U M g).obj B) :
    h = h' ≫ eqToHom (congrArg (fun q => (D.derivedFixedPullback W U M q).obj B) same.symm) ↔
      ∀ s x, (FixedModel.Hom.modelHom h).hom.onSort s x =
        cast (congrArg B.model.obj.carrier
          (congrArg (fun q => (D.selectedRepresentative U.val q).onSort s) same.symm))
          ((FixedModel.Hom.modelHom h').hom.onSort s x) := by
  subst g
  simp only [eqToHom_refl, Category.comp_id, cast_eq]
  constructor
  · rintro rfl s x
    rfl
  · intro e
    exact FixedModel.Hom.ext (Model.hom_ext e)

/-- A square of arbitrary original symbols is determined by its theory
equation and the two raw compositions on all actual source carriers. -/
theorem derivedOriginalIndexedSquare_iff
    {A B A' B' : TotalCategory (D.derivedFixedSemantics W U M)}
    (f : A.base ⟶ B.base) (g : A'.base ⟶ B'.base)
    (a : A.base ⟶ A'.base) (b : B.base ⟶ B'.base)
    (H : D.DerivedOriginalSymbols W U M f A.fiber B.fiber)
    (K : D.DerivedOriginalSymbols W U M g A'.fiber B'.fiber)
    (L : D.DerivedOriginalSymbols W U M a A.fiber A'.fiber)
    (N : D.DerivedOriginalSymbols W U M b B.fiber B'.fiber) :
    let P := D.derivedOriginalMode W U M
    P.arrow ⟨A,B,f,H⟩ ≫ P.arrow ⟨B,B',b,N⟩ =
      P.arrow ⟨A,A',a,L⟩ ≫ P.arrow ⟨A',B',g,K⟩ ↔
    ∃ same : f ≫ b = a ≫ g, ∀ s x,
      D.derivedOriginalComposeValues W U M f b A.fiber B.fiber B'.fiber H N s x =
        cast (congrArg B'.fiber.model.obj.carrier
          (congrArg (fun q => (D.selectedRepresentative U.val q).onSort s) same.symm))
          (D.derivedOriginalComposeValues W U M a g A.fiber A'.fiber B'.fiber L K s x) := by
  dsimp only
  rw [Pseudofunctor.CoGrothendieck.Hom.ext_iff]
  apply exists_congr
  intro same
  rw [D.state_iff_components W U M A.fiber B'.fiber same]
  let P := D.derivedOriginalMode W U M
  let F := D.derivedFixedSemantics W U M
  change (∀ s x,
    (FixedModel.Hom.modelHom (P.evaluate f A.fiber B.fiber H ≫
      (D.derivedFixedPullback W U M f).map (P.evaluate b B.fiber B'.fiber N) ≫
      (F.mapComp b.op.toLoc f.op.toLoc).inv.toNatTrans.app B'.fiber)).hom.onSort s x =
    cast _ ((FixedModel.Hom.modelHom (P.evaluate a A.fiber A'.fiber L ≫
      (D.derivedFixedPullback W U M a).map (P.evaluate g A'.fiber B'.fiber K) ≫
      (F.mapComp g.op.toLoc a.op.toLoc).inv.toNatTrans.app B'.fiber)).hom.onSort s x)) ↔ _
  have left := D.evaluatedComposite_component W U M f b A.fiber B.fiber B'.fiber H N
  have right := D.evaluatedComposite_component W U M a g A.fiber A'.fiber B'.fiber L K
  let outputCast (s : (DeclarationContext.Selected.signature (U.val.val A.base)).SortType) :=
    congrArg B'.fiber.model.obj.carrier
      (congrArg (fun q => (D.selectedRepresentative U.val q).onSort s)
        (show f ≫ b = a ≫ g from same).symm)
  constructor
  · intro commute s x
    exact (left s x).symm.trans ((commute s x).trans (congrArg (cast (outputCast s)) (right s x)))
  · intro commute s x
    exact (left s x).trans ((commute s x).trans (congrArg (cast (outputCast s)) (right s x).symm))

/-- The raw comparison uses independent endpoint symbol pairs, with the
same source functions in the component equation as on each written edge. -/
def DerivedOriginalRawComparison {x y : (D.derivedOriginalMode W U M).Object}
    (a : (D.derivedOriginalMode W U M).EndpointComparison x.source y.source)
    (b : (D.derivedOriginalMode W U M).EndpointComparison x.target y.target) : Prop :=
  ∃ same : x.interpretation ≫ b.theory.hom = a.theory.hom ≫ y.interpretation, ∀ s t,
    D.derivedOriginalComposeValues W U M x.interpretation b.theory.hom
      x.source.fiber x.target.fiber y.target.fiber x.symbols b.forward s t =
    cast (congrArg y.target.fiber.model.obj.carrier
      (congrArg (fun q => (D.selectedRepresentative U.val q).onSort s) same.symm))
      (D.derivedOriginalComposeValues W U M a.theory.hom y.interpretation
        x.source.fiber y.source.fiber y.target.fiber a.forward y.symbols s t)

/-- Exchange the two tests of a primitive square while preserving both
endpoint comparisons, before specializing to any particular realization. -/
private def rawSquareEquiv {F : TheorySemantics J} (P : PrimitiveTheoryMode F)
    (x y : P.Comparisons)
    (raw : P.EndpointComparison x.source y.source → P.EndpointComparison x.target y.target → Prop)
    (valid : ∀ a b, P.arrow x ≫ (P.endpointIso b).hom = (P.endpointIso a).hom ≫ P.arrow y ↔ raw a b) :
    {ab : P.EndpointComparison x.source y.source × P.EndpointComparison x.target y.target //
      raw ab.1 ab.2} ≃ P.Square x y where
  toFun ab := by
    have square := (P.comparison_iff x y _ _).mp ((valid _ _).mpr ab.property)
    exact ⟨ab.val.1, ab.val.2, square.choose, square.choose_spec⟩
  invFun square := ⟨(square.left, square.right), (valid _ _).mp ((P.comparison_iff x y _ _).mpr
    ⟨square.theory, square.state⟩)⟩
  left_inv ab := Subtype.ext rfl
  right_inv square := by
    cases square
    rfl

private theorem derivedOriginalRawComparison_iff (x y : (D.derivedOriginalMode W U M).Comparisons)
    (a : (D.derivedOriginalMode W U M).EndpointComparison x.source y.source)
    (b : (D.derivedOriginalMode W U M).EndpointComparison x.target y.target) :
    let P := D.derivedOriginalMode W U M
    P.arrow x ≫ (P.endpointIso b).hom = (P.endpointIso a).hom ≫ P.arrow y ↔
      D.DerivedOriginalRawComparison W U M (x := x) (y := y) a b :=
  D.derivedOriginalIndexedSquare_iff W U M x.interpretation y.interpretation
    a.theory.hom b.theory.hom x.symbols y.symbols a.forward b.forward

/-- Recover every actual comparison from its forward and reverse endpoint
data, the theory equation and the raw component equation. -/
def derivedOriginalRawComparisonEquiv (x y : (D.derivedOriginalMode W U M).Comparisons) :
    {ab : (D.derivedOriginalMode W U M).EndpointComparison x.source y.source ×
      (D.derivedOriginalMode W U M).EndpointComparison x.target y.target //
      D.DerivedOriginalRawComparison W U M (x := x) (y := y) ab.1 ab.2} ≃ (x ⟶ y) := by
  let P := D.derivedOriginalMode W U M
  exact (rawSquareEquiv P x y
    (D.DerivedOriginalRawComparison W U M (x := x) (y := y))
    (D.derivedOriginalRawComparison_iff W U M x y)).trans (P.squareEquiv x y)

end SHIGURE.SemanticChanges.TheoryPresentationData
end
