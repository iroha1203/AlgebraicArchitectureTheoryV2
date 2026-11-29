import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualComparisons
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Original splitting comparisons before residual-source descent

Splitting comparisons use their actual sheaf-section maps. Pulling an
original splitting through a structural arrow keeps its named labels and
uses the original Cartesian set transition. Preservation of operations
and allowed input subsheaves is proved separately from this input data.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualTransport

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts
open scoped TensorProduct Classical

universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}

/-- Comparing a splitting with itself is the original identity on every
written type. No residual ideal or relation quotient enters this equality. -/
theorem splittingCarrierIso_onType_self (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) (p : LinearInputType B.ModuleSort B.SetSort) :
    (splittingCarrierIso admissible T c c U).onType p =
      LinearEquiv.refl Γ(T.base, U.1) (p.interpret (B.affineCarriers T c U)) := by
  ext x
  apply (B.affineTypeEquiv admissible T c U p).injective
  exact splittingCarrierIso_onType admissible T c c U p x

/-- Three actual splitting comparisons obey the original input cocycle.
The intermediate actual section comparison cancels before any descent. -/
theorem splittingCarrierIso_onType_trans (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' c'' : CommonSplittingChart B T)
    (U : T.base.affineOpens) (p : LinearInputType B.ModuleSort B.SetSort) :
    ((splittingCarrierIso admissible T c c' U).onType p).trans
      ((splittingCarrierIso admissible T c' c'' U).onType p) =
        (splittingCarrierIso admissible T c c'' U).onType p := by
  ext x
  apply (B.affineTypeEquiv admissible T c'' U p).injective
  change B.affineTypeEquiv admissible T c'' U p
      ((splittingCarrierIso admissible T c' c'' U).onType p
        ((splittingCarrierIso admissible T c c' U).onType p x)) =
    B.affineTypeEquiv admissible T c'' U p
      ((splittingCarrierIso admissible T c c'' U).onType p x)
  rw [splittingCarrierIso_onType, splittingCarrierIso_onType, splittingCarrierIso_onType]

/-- The pulled-back splitting is an actual sheaf isomorphism built from
its original Cartesian transition and the original chosen set splitting. -/
def pullbackSplittingIso (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (j : B.SetSort) : B.setCarrier T' j ≅ splitFppfSet T'.base (c.Label j) := by
  haveI : IsIso (B.setTransition f j) := admissible.2 f j
  let e : B.setCarrier T j ≅ splitFppfSet T.base (c.Label j) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (c.split j)
  exact (asIso (B.setTransition f j)).symm ≪≫
    (fppfTopology.overMapPullback (Type u) f.base).mapIso e ≪≫
      splitFppfSetPullbackIso f.base (c.Label j)

/-- The actual splitting comparison has the original set-transition
square; its inverse is not chosen from a residual-descent conclusion. -/
theorem pullbackSplittingIso_transition (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (j : B.SetSort) :
    let e : B.setCarrier T j ≅ splitFppfSet T.base (c.Label j) :=
      (fullyFaithfulSheafToPresheaf _ _).preimageIso (c.split j)
    B.setTransition f j ≫ (pullbackSplittingIso admissible f c j).hom =
      (fppfTopology.overMapPullback (Type u) f.base).map e.hom ≫
        (splitFppfSetPullbackIso f.base (c.Label j)).hom := by
  haveI : IsIso (B.setTransition f j) := admissible.2 f j
  change (asIso (B.setTransition f j)).hom ≫
    (asIso (B.setTransition f j)).inv ≫ _ ≫ _ = _
  simp only [Iso.hom_inv_id_assoc, Functor.mapIso_hom]

/-- Pulling an original common splitting through an actual structural
arrow keeps every named label and uses the original Cartesian set transition. -/
def pullbackCommonChart (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T) :
    CommonSplittingChart B T' where
  Label := c.Label
  split j := (sheafToPresheaf _ _).mapIso (pullbackSplittingIso admissible f c j)
  setMap := c.setMap

/-- Finite original set-input tuples have an actual Cartesian transition.
The product comparison is independent of the quantity and Law conclusions. -/
theorem setInputTransition_isIso (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) {n : ℕ} (j : Fin n → B.SetSort) :
    IsIso (B.setInputTransition f j) := by
  let H := fppfTopology.overMapPullback (Type u) f.base
  let D := fun i => B.setCarrier T (j i)
  haveI (i : Fin n) : IsIso (B.setTransition f (j i)) := admissible.2 f (j i)
  have factor : B.setInputTransition f j =
      piComparison H D ≫ Limits.Pi.map (fun i => B.setTransition f (j i)) := by
    apply Pi.hom_ext
    intro i
    simp only [H, D, PrimitiveStructureOnStack.setInputTransition, Pi.lift_π,
      Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc]
  haveI : PreservesLimit (Discrete.functor D) H := by
    let G := sheafToPresheaf (fppfTopology.over T'.base) (Type u)
    haveI : PreservesLimit (Discrete.functor D) (H ⋙ G) := by
      change PreservesLimit (Discrete.functor D)
        (sheafToPresheaf (fppfTopology.over T.base) (Type u) ⋙
          (Functor.whiskeringLeft (Over T'.base)ᵒᵖ (Over T.base)ᵒᵖ (Type u)).obj
            (Over.map f.base).op)
      infer_instance
    exact preservesLimit_of_reflects_of_preserves H G
  rw [factor]
  infer_instance

/-- Read the original local label from an actual set-carrier section. -/
def chartLabel {T : CoGrothendieck F} (c : CommonSplittingChart B T)
    (j : B.SetSort) (W : (Over T.base)ᵒᵖ) (s : (B.setCarrier T j).val.obj W) :
    LocallyConstant W.unop.left (c.Label j) := (c.split j).hom.app W s

/-- Reading an actual chart operation through its output splitting gives
its original operation on the original local input labels. -/
theorem operationSheaf_split_apply {T : CoGrothendieck F}
    (c : CommonSplittingChart B T) (o : B.setSignature.Symbol)
    (W : (Over T.base)ᵒᵖ)
    (s : (Limits.piObj (fun i => B.setCarrier T (B.setSignature.input o i))).val.obj W)
    (x : W.unop.left) :
    chartLabel c (B.setSignature.output o) W ((c.operationSheaf o).val.app W s) x =
      c.setMap o (fun i => chartLabel c (B.setSignature.input o i) W
        ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app W s) x) := by
  change LocallyConstant.toFun (X := W.unop.left) (Y := c.Label (B.setSignature.output o))
    ((c.split (B.setSignature.output o)).hom.app W
      ((c.split (B.setSignature.output o)).inv.app W _)) x = _
  exact congrArg (fun l : LocallyConstant W.unop.left
    (c.Label (B.setSignature.output o)) => l x)
      (FunctorToTypes.inv_hom_id_app_apply _ _ (c.split (B.setSignature.output o)) W _)

/-- Pullback retains each original set-operation label map. -/
theorem pullbackCommonChart_setMap (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (o : B.setSignature.Symbol) :
    (pullbackCommonChart admissible f c).setMap o = c.setMap o := rfl

/-- The input subset accompanying a pulled-back splitting is the same
original subset of named labels. Its subsheaf comparison is a separate proof. -/
def pullbackCommonLawChart (P : StackQuantityProblem B)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c) :
    CommonLawSplittingChart P T' (pullbackCommonChart admissible f c) where
  allowedLabels := d.allowedLabels

/-- The pulled-back law chart retains the originally prescribed subset. -/
theorem pullbackCommonLawChart_allowedLabels (P : StackQuantityProblem B)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (l : P.laws.Law) :
    (pullbackCommonLawChart P admissible f c d).allowedLabels l = d.allowedLabels l := rfl

/-- The actual pulled-back splitting reads the original local label after
applying the original Cartesian transition. -/
theorem pullbackCommonChart_split_apply (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (j : B.SetSort) (W : (Over T'.base)ᵒᵖ)
    (s : (B.setCarrier T j).val.obj ((Over.map f.base).op.obj W)) :
    chartLabel (pullbackCommonChart admissible f c) j W
      ((B.setTransition f j).val.app W s) =
      chartLabel c j ((Over.map f.base).op.obj W) s := by
  let H := fppfTopology.overMapPullback (Type u) f.base
  have h := congrArg
    (fun m : H.obj (B.setCarrier T j) ⟶ splitFppfSet T'.base (c.Label j) =>
      m.val.app W s) (pullbackSplittingIso_transition admissible f c j)
  exact h

/-- Each projection of the actual original tuple transition has the
prescribed original primitive set-transition formula. -/
theorem setInputTransition_π_apply {T T' : CoGrothendieck F} (f : T' ⟶ T)
    {n : ℕ} (j : Fin n → B.SetSort) (i : Fin n) (W : (Over T'.base)ᵒᵖ)
    (s : (Limits.piObj (fun i => B.setCarrier T (j i))).val.obj
      ((Over.map f.base).op.obj W)) :
    (Limits.Pi.π (fun i => B.setCarrier T' (j i)) i).val.app W
      ((B.setInputTransition f j).val.app W s) =
    (B.setTransition f (j i)).val.app W
      ((Limits.Pi.π (fun i => B.setCarrier T (j i)) i).val.app
        ((Over.map f.base).op.obj W) s) := by
  let H := fppfTopology.overMapPullback (Type u) f.base
  have h : B.setInputTransition f j ≫ Limits.Pi.π (fun i => B.setCarrier T' (j i)) i =
      H.map (Limits.Pi.π (fun i => B.setCarrier T (j i)) i) ≫ B.setTransition f (j i) :=
    Limits.Pi.lift_π _ i
  exact congrArg (fun m : H.obj (Limits.piObj (fun i => B.setCarrier T (j i))) ⟶
    B.setCarrier T' (j i) => m.val.app W s) h

/-- Every original set-operation chart has its actual pullback square.
Only primitive set transitions and their prescribed label splitting enter. -/
theorem operationSheaf_pullback (admissible : B.HasAdmissibleCarriers)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (o : B.setSignature.Symbol) :
    (fppfTopology.overMapPullback (Type u) f.base).map (c.operationSheaf o) ≫
        B.setTransition f (B.setSignature.output o) =
      B.setInputTransition f (B.setSignature.input o) ≫
        (pullbackCommonChart admissible f c).operationSheaf o := by
  apply (cancel_mono (pullbackSplittingIso admissible f c (B.setSignature.output o)).hom).1
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext W s
  apply LocallyConstant.ext
  intro x
  change chartLabel (pullbackCommonChart admissible f c) (B.setSignature.output o) W
      ((B.setTransition f (B.setSignature.output o)).val.app W
        ((c.operationSheaf o).val.app ((Over.map f.base).op.obj W) s)) x =
    chartLabel (pullbackCommonChart admissible f c) (B.setSignature.output o) W
      (((pullbackCommonChart admissible f c).operationSheaf o).val.app W
        ((B.setInputTransition f (B.setSignature.input o)).val.app W s)) x
  rw [pullbackCommonChart_split_apply]
  calc
    _ = c.setMap o (fun i => chartLabel c (B.setSignature.input o i)
        ((Over.map f.base).op.obj W)
        ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app
          ((Over.map f.base).op.obj W) s) x) :=
      operationSheaf_split_apply c o ((Over.map f.base).op.obj W) s x
    _ = (pullbackCommonChart admissible f c).setMap o (fun i =>
        chartLabel (pullbackCommonChart admissible f c) (B.setSignature.input o i) W
          ((Limits.Pi.π (fun i => B.setCarrier T' (B.setSignature.input o i)) i).val.app W
            ((B.setInputTransition f (B.setSignature.input o)).val.app W s)) x) := by
      change c.setMap o _ = c.setMap o _
      congr 1
      funext i
      have hp := setInputTransition_π_apply f (B.setSignature.input o) i W s
      have hl := pullbackCommonChart_split_apply admissible f c
        (B.setSignature.input o i) W
        ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app
          ((Over.map f.base).op.obj W) s)
      exact congrArg (fun l : LocallyConstant W.unop.left
        (c.Label (B.setSignature.input o i)) => l x)
          ((congrArg (chartLabel (pullbackCommonChart admissible f c)
            (B.setSignature.input o i) W) hp).trans hl).symm
    _ = _ := (operationSheaf_split_apply (pullbackCommonChart admissible f c) o W
      ((B.setInputTransition f (B.setSignature.input o)).val.app W s) x).symm

/-- Original operation compatibility derives validity of the pulled-back
set-operation chart; no pulled-back operation certificate is requested. -/
theorem pullbackCommonChart_preservesOperations (admissible : B.HasAdmissibleCarriers)
    (compatible : B.PreservesSetOperations) {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (c : CommonSplittingChart B T) (hc : c.PreservesOperations) :
    (pullbackCommonChart admissible f c).PreservesOperations := by
  intro o
  haveI : IsIso (B.setInputTransition f (B.setSignature.input o)) :=
    setInputTransition_isIso admissible f _
  apply (cancel_epi (B.setInputTransition f (B.setSignature.input o))).1
  rw [← compatible f o, ← hc o]
  exact (operationSheaf_pullback admissible f c o).symm

/-- The original allowed-input subsheaf, read in its prescribed splitting,
has exactly the original admissible label components. -/
theorem allowedSheafMap_split_apply (P : StackQuantityProblem B)
    {T : CoGrothendieck F} (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (l : P.laws.Law)
    (W : (Over T.base)ᵒᵖ)
    (s : LocallyConstant W.unop.left {a // a ∈ d.allowedLabels l})
    (i : Fin (P.laws.inputs l).setArity) (x : W.unop.left) :
    chartLabel c ((P.laws.inputs l).setType i) W
      ((Limits.Pi.π (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) i).val.app W
        ((d.allowedSheafMap l).val.app W s)) x = (s x).val i := by
  have h : (Limits.Pi.π (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) i).val.app W
      ((d.allowedSheafMap l).val.app W s) =
      (c.split ((P.laws.inputs l).setType i)).inv.app W
        (LocallyConstant.map (fun a : {a // a ∈ d.allowedLabels l} => a.val i) s) := by
    let a : splitSetPresheaf T.base {a // a ∈ d.allowedLabels l} ⟶
        splitSetPresheaf T.base (c.Label ((P.laws.inputs l).setType i)) := {
      app V s := LocallyConstant.map (fun a : {a // a ∈ d.allowedLabels l} => a.val i) s
      naturality := by
        intro U V f
        funext z
        apply LocallyConstant.ext
        intro t
        rfl }
    have hp : d.allowedSheafMap l ≫
        Limits.Pi.π (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) i =
        ⟨a ≫ (c.split ((P.laws.inputs l).setType i)).inv⟩ := Limits.Pi.lift_π _ i
    exact congrArg (fun m : splitFppfSet T.base {a // a ∈ d.allowedLabels l} ⟶
      B.setCarrier T ((P.laws.inputs l).setType i) => m.val.app W s) hp
  change LocallyConstant.toFun (X := W.unop.left)
    (Y := c.Label ((P.laws.inputs l).setType i))
    ((c.split ((P.laws.inputs l).setType i)).hom.app W _) x = _
  rw [h, FunctorToTypes.inv_hom_id_app_apply]
  rfl


/-- Pullback retains the original allowed-input subsheaf inclusion under
its original tuple transition, before any residual ideal is constructed. -/
theorem allowedSheafMap_pullback (P : StackQuantityProblem B)
    (admissible : B.HasAdmissibleCarriers) {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (l : P.laws.Law) :
    (fppfTopology.overMapPullback (Type u) f.base).map (d.allowedSheafMap l) ≫
        B.setInputTransition f ((P.laws.inputs l).setType) =
      (splitFppfSetPullbackIso f.base {a // a ∈ d.allowedLabels l}).hom ≫
        (pullbackCommonLawChart P admissible f c d).allowedSheafMap l := by
  apply Limits.Pi.hom_ext
  intro i
  apply (cancel_mono
    (pullbackSplittingIso admissible f c ((P.laws.inputs l).setType i)).hom).1
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext W s
  apply LocallyConstant.ext
  intro x
  change chartLabel (pullbackCommonChart admissible f c) ((P.laws.inputs l).setType i) W
      ((Limits.Pi.π (fun i => B.setCarrier T' ((P.laws.inputs l).setType i)) i).val.app W
        ((B.setInputTransition f ((P.laws.inputs l).setType)).val.app W
          ((d.allowedSheafMap l).val.app ((Over.map f.base).op.obj W) s))) x =
    chartLabel (pullbackCommonChart admissible f c) ((P.laws.inputs l).setType i) W
      ((Limits.Pi.π (fun i => B.setCarrier T' ((P.laws.inputs l).setType i)) i).val.app W
        (((pullbackCommonLawChart P admissible f c d).allowedSheafMap l).val.app W s)) x
  rw [setInputTransition_π_apply, pullbackCommonChart_split_apply]
  exact (allowedSheafMap_split_apply P c d l ((Over.map f.base).op.obj W) s i x).trans
    (allowedSheafMap_split_apply P (pullbackCommonChart admissible f c)
      (pullbackCommonLawChart P admissible f c d) l W s i x).symm

/-- Original compatibility of the allowed-input subsheaves derives the
pulled-back chart condition. It is not supplied as a new conclusion witness. -/
theorem pullbackCommonLawChart_preservesInputs (P : StackQuantityProblem B)
    (admissible : B.HasAdmissibleCarriers) (compatible : P.HasCompatibleLawInputs)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (hd : d.PreservesInputs) :
    (pullbackCommonLawChart P admissible f c d).PreservesInputs := by
  intro l
  obtain ⟨e, he⟩ := hd l
  haveI : IsIso (P.allowedInputTransition f l) := compatible.2.1 f l
  let H := fppfTopology.overMapPullback (Type u) f.base
  refine ⟨(asIso (P.allowedInputTransition f l)).symm ≪≫ H.mapIso e ≪≫
    splitFppfSetPullbackIso f.base {a // a ∈ d.allowedLabels l}, ?_⟩
  apply (cancel_epi (P.allowedInputTransition f l)).1
  change (asIso (P.allowedInputTransition f l)).hom ≫
      (asIso (P.allowedInputTransition f l)).inv ≫ H.map e.hom ≫
        (splitFppfSetPullbackIso f.base {a // a ∈ d.allowedLabels l}).hom ≫
          (pullbackCommonLawChart P admissible f c d).allowedSheafMap l =
    P.allowedInputTransition f l ≫ P.allowedInputMap T' l
  rw [Iso.hom_inv_id_assoc, ← allowedSheafMap_pullback,
    ← H.map_comp_assoc, he, compatible.2.2 f l]

end SHIGURE.StackQuantities.ResidualTransport
