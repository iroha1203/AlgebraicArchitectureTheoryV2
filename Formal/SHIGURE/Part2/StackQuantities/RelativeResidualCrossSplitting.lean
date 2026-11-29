import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualLocalization
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleGlobalSplits
import Formal.SHIGURE.Part2.StackQuantities.SplitFreeModuleAffineLocallyConstant

/-! # Original varying labels and affine residual comparisons

The actual free-module splitting comparison is normalized to its locally
constant idempotent row. Original set operations and allowed-input sheaves
are compared before applying written scalar Laws.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualCrossSplitting
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts ResidualTransport ResidualLocalization
open scoped TensorProduct Classical
universe u
/-- Invert an actual module-isomorphism section equation while the
objects and maps are still abstract. -/
private theorem moduleIso_inv_app_eq {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : M.val.obj (op U)) (y : N.val.obj (op U))
    (h : e.hom.val.app (op U) x = y) : x = e.inv.val.app (op U) y := by
  have hid := congrArg (fun m : M ⟶ M => m.val.app (op U) x) e.hom_inv_id
  exact hid.symm.trans (congrArg (e.inv.val.app (op U)) h)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}

/-- An original named label in one splitting becomes its actual locally
constant label in another splitting of the same original sheaf. -/
def splittingLabel (T : CoGrothendieck F) (c c' : CommonSplittingChart B T)
    (j : B.SetSort) (x : c.Label j) : LocallyConstant T.base (c'.Label j) :=
  chartLabel c' j (op (Over.mk (𝟙 T.base)))
    ((c.split j).inv.app (op (Over.mk (𝟙 T.base))) (LocallyConstant.const T.base x))

/-- The prescribed constant label gives an actual original-carrier
section map on the entire big fppf slice. -/
def chartConstantInput {T : CoGrothendieck F} (c : CommonSplittingChart B T)
    (j : B.SetSort) (x : c.Label j) : splitFppfSet T.base PUnit.{u+1} ⟶ B.setCarrier T j := by
  let a : splitSetPresheaf T.base PUnit.{u+1} ⟶ splitSetPresheaf T.base (c.Label j) := {
    app W _ := LocallyConstant.const W.unop.left x
    naturality := by
      intro U V f
      funext s
      apply LocallyConstant.ext
      intro z
      rfl }
  exact ⟨a ≫ (c.split j).inv⟩

/-- A tuple of original named labels is realized as an actual original
product-sheaf section, with no replacement of that sheaf by a global label set. -/
def chartTupleSection {T : CoGrothendieck F} (c : CommonSplittingChart B T)
    {n : ℕ} (j : Fin n → B.SetSort) (γ : ∀ i, c.Label (j i)) :
    (Limits.piObj (fun i => B.setCarrier T (j i))).val.obj (op (Over.mk (𝟙 T.base))) :=
  (Limits.Pi.lift (fun i => chartConstantInput c (j i) (γ i))).val.app
    (op (Over.mk (𝟙 T.base))) (LocallyConstant.const T.base PUnit.unit)

/-- Each original product component is its prescribed actual carrier section. -/
theorem chartTupleSection_π {T : CoGrothendieck F} (c : CommonSplittingChart B T)
    {n : ℕ} (j : Fin n → B.SetSort) (γ : ∀ i, c.Label (j i)) (i : Fin n) :
    (Limits.Pi.π (fun i => B.setCarrier T (j i)) i).val.app (op (Over.mk (𝟙 T.base)))
      (chartTupleSection c j γ) =
      (c.split (j i)).inv.app (op (Over.mk (𝟙 T.base)))
        (LocallyConstant.const T.base (γ i)) := by
  exact congrArg (fun m : splitFppfSet T.base PUnit.{u+1} ⟶ B.setCarrier T (j i) =>
    m.val.app (op (Over.mk (𝟙 T.base))) (LocallyConstant.const T.base PUnit.unit))
      (Limits.Pi.lift_π (fun i => chartConstantInput c (j i) (γ i)) i)

/-- An unchanged splitting reads its original constant input label. -/
theorem splittingLabel_self (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (j : B.SetSort) (x : c.Label j) :
    splittingLabel T c c j x = LocallyConstant.const T.base x :=
  FunctorToTypes.inv_hom_id_app_apply _ _ (c.split j) (op (Over.mk (𝟙 T.base))) _

/-- Each named tuple component in a second splitting is its actual
locally varying label in that splitting. -/
theorem chartTupleSection_label {T : CoGrothendieck F} (c c' : CommonSplittingChart B T)
    {n : ℕ} (j : Fin n → B.SetSort) (γ : ∀ i, c.Label (j i)) (i : Fin n) :
    chartLabel c' (j i) (op (Over.mk (𝟙 T.base)))
      ((Limits.Pi.π (fun i => B.setCarrier T (j i)) i).val.app (op (Over.mk (𝟙 T.base)))
        (chartTupleSection c j γ)) = splittingLabel T c c' (j i) (γ i) :=
  congrArg (chartLabel c' (j i) (op (Over.mk (𝟙 T.base)))) (chartTupleSection_π c j γ i)

/-- An original chart operation on the original constant input tuple has
its prescribed output label as an actual carrier section. -/
theorem operationSheaf_chartTupleSection {T : CoGrothendieck F}
    (c : CommonSplittingChart B T) (o : B.setSignature.Symbol)
    (γ : ∀ i, c.Label (B.setSignature.input o i)) :
    (c.operationSheaf o).val.app (op (Over.mk (𝟙 T.base)))
        (chartTupleSection c (B.setSignature.input o) γ) =
      (c.split (B.setSignature.output o)).inv.app (op (Over.mk (𝟙 T.base)))
        (LocallyConstant.const T.base (c.setMap o γ)) := by
  let W := op (Over.mk (𝟙 T.base))
  let s := chartTupleSection c (B.setSignature.input o) γ
  have h : chartLabel c (B.setSignature.output o) W ((c.operationSheaf o).val.app W s) =
      LocallyConstant.const T.base (c.setMap o γ) := by
    apply LocallyConstant.ext
    intro t
    calc
      _ = c.setMap o (fun i => chartLabel c (B.setSignature.input o i) W
          ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app W s) t) :=
        operationSheaf_split_apply c o W s t
      _ = _ := by
        apply congrArg (c.setMap o)
        funext i
        exact congrArg (fun l : LocallyConstant T.base (c.Label (B.setSignature.input o i)) => l t)
          ((chartTupleSection_label c c (B.setSignature.input o) γ i).trans
            (splittingLabel_self T c (B.setSignature.input o i) (γ i)))
  exact (FunctorToTypes.hom_inv_id_app_apply _ _ (c.split (B.setSignature.output o)) W
    ((c.operationSheaf o).val.app W s)).symm.trans
      (congrArg ((c.split (B.setSignature.output o)).inv.app W) h)

/-- Original set-operation compatibility forces the actual varying labels
to preserve the original named operation at every point. -/
theorem splittingLabel_preservesOperations {T : CoGrothendieck F}
    (c c' : CommonSplittingChart B T) (hc : c.PreservesOperations)
    (hc' : c'.PreservesOperations) (o : B.setSignature.Symbol)
    (γ : ∀ i, c.Label (B.setSignature.input o i)) (t : T.base) :
    splittingLabel T c c' (B.setSignature.output o) (c.setMap o γ) t =
      c'.setMap o (fun i => splittingLabel T c c' (B.setSignature.input o i) (γ i) t) := by
  let W := op (Over.mk (𝟙 T.base))
  let s := chartTupleSection c (B.setSignature.input o) γ
  have hop : c.operationSheaf o = c'.operationSheaf o := (hc o).trans (hc' o).symm
  calc
    _ = chartLabel c' (B.setSignature.output o) W ((c.operationSheaf o).val.app W s) t :=
      congrArg (fun z : (B.setCarrier T (B.setSignature.output o)).val.obj W =>
        chartLabel c' (B.setSignature.output o) W z t)
          (operationSheaf_chartTupleSection c o γ).symm
    _ = chartLabel c' (B.setSignature.output o) W ((c'.operationSheaf o).val.app W s) t :=
      congrArg (fun m : Limits.piObj (fun i => B.setCarrier T (B.setSignature.input o i)) ⟶
        B.setCarrier T (B.setSignature.output o) =>
          chartLabel c' (B.setSignature.output o) W (m.val.app W s) t) hop
    _ = c'.setMap o (fun i => chartLabel c' (B.setSignature.input o i) W
        ((Limits.Pi.π (fun i => B.setCarrier T (B.setSignature.input o i)) i).val.app W s) t) :=
      operationSheaf_split_apply c' o W s t
    _ = _ := by
      apply congrArg (c'.setMap o)
      funext i
      exact congrArg (fun l : LocallyConstant T.base (c'.Label (B.setSignature.input o i)) => l t)
        (chartTupleSection_label c c' (B.setSignature.input o) γ i)

/-- The actual comparison of original affine label modules is its locally
constant idempotent coefficient row. It need not be one global permutation. -/
theorem splittingCarrierIso_setIso_single (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T) (U : T.base.affineOpens)
    (j : B.SetSort) (x : c.Label j) :
    (splittingCarrierIso admissible T c c' U).setIso j (Finsupp.single x 1) =
      Copying.labelCoefficients ((splittingLabel T c c' j x).comap
        ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩) := by
  let D := B.setCarrier T j
  let hD := c.carriers_locallySplit j
  let eOld := freeFppfSetModuleSplitIso D hD (c.split j)
  let eNew := freeFppfSetModuleSplitIso D (c'.carriers_locallySplit j) (c'.split j)
  let a := splitFreeModuleChangeSplitting (c.split j) (c'.split j)
  let s := SheafOfModules.freeSection (R := T.base.ringCatSheaf) x
  have heNew : freeFppfSetModuleSplitIso D hD (c'.split j) = eNew := rfl
  have hcomp : eOld.inv ≫ eNew.hom = a.hom := by
    have h := congrArg Iso.hom
      (freeFppfSetModuleSplitIso_conjugation D hD (c.split j) (c'.split j))
    rw [heNew] at h
    exact h
  have hcompU : eNew.hom.val.app (op U.1) (eOld.inv.val.app (op U.1) (s.val (op U.1))) =
      a.hom.val.app (op U.1) (s.val (op U.1)) :=
    congrArg (fun m : splitFreeModule T.base (c.Label j) ⟶
      splitFreeModule T.base (c'.Label j) => m.val.app (op U.1) (s.val (op U.1))) hcomp
  have hgen : a.hom.val.app (op U.1) (s.val (op U.1)) =
      (locallyConstantModuleSection (splitFreeModule T.base (c'.Label j))
        (splittingLabel T c c' j x)
        (fun y => SheafOfModules.freeSection (R := T.base.ringCatSheaf) y)).val (op U.1) :=
    congrArg (fun t : (splitFreeModule T.base (c'.Label j)).sections => t.val (op U.1))
      (splitSetFreeModuleMap_generator T.base ((c.split j).inv ≫ (c'.split j).hom) x)
  apply (B.affineTypeEquiv admissible T c' U (.freeSet j)).injective
  calc
    _ = B.affineTypeEquiv admissible T c U (.freeSet j) (Finsupp.single x 1) :=
      splittingCarrierIso_onType admissible T c c' U (.freeSet j) (Finsupp.single x 1)
    _ = eOld.inv.val.app (op U.1) (s.val (op U.1)) :=
      affineTypeEquiv_freeSet_single admissible T c U j x
    _ = _ := by
      change eOld.inv.val.app (op U.1) (s.val (op U.1)) =
        eNew.inv.val.app (op U.1)
          ((splitFreeModuleAffineSections T.base (c'.Label j) U).inv
            (Copying.labelCoefficients ((splittingLabel T c c' j x).comap
              ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩)))
      rw [splitFreeModuleAffineSections_inv_labelCoefficients]
      exact moduleIso_inv_app_eq eNew U.1 _ _ (hcompU.trans hgen)

/-- Copying rows follow from the original actual set-sheaf comparison.
No copying-preservation certificate or global label permutation is input. -/
theorem splittingCarrierIso_preservesCopying (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T) (U : T.base.affineOpens) :
    (splittingCarrierIso admissible T c c' U).PreservesCopying := by
  intro j x
  rw [splittingCarrierIso_setIso_single]
  exact Copying.isCopyRow_labelCoefficients _

/-- The original allowed-input subsheaves force the actual varying tuple
of labels to remain in the prescribed target subset at every point. -/
theorem splittingLabel_preservesAllowed (P : StackQuantityProblem B)
    {T : CoGrothendieck F} (c c' : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (d' : CommonLawSplittingChart P T c')
    (hd : d.PreservesInputs) (hd' : d'.PreservesInputs) (l : P.laws.Law)
    (γ : ∀ i, c.Label ((P.laws.inputs l).setType i)) (hγ : γ ∈ d.allowedLabels l)
    (t : T.base) :
    (fun i => splittingLabel T c c' ((P.laws.inputs l).setType i) (γ i) t) ∈
      d'.allowedLabels l := by
  obtain ⟨e, he⟩ := hd l
  obtain ⟨e', he'⟩ := hd' l
  let W := op (Over.mk (𝟙 T.base))
  let a : {a // a ∈ d.allowedLabels l} := ⟨γ, hγ⟩
  let u := e.inv.val.app W (LocallyConstant.const T.base a)
  let β : LocallyConstant T.base {a // a ∈ d'.allowedLabels l} := e'.hom.val.app W u
  have heval : e.hom.val.app W u = LocallyConstant.const T.base a :=
    FunctorToTypes.inv_hom_id_app_apply _ _ ((sheafToPresheaf _ _).mapIso e) W _
  have hOld : (d.allowedSheafMap l).val.app W (LocallyConstant.const T.base a) =
      (P.allowedInputMap T l).val.app W u := by
    have h := congrArg (fun m : P.allowedInputSheaf T l ⟶
      Limits.piObj (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) => m.val.app W u) he
    change (d.allowedSheafMap l).val.app W (e.hom.val.app W u) = _ at h
    rw [heval] at h
    exact h
  have hNew : (P.allowedInputMap T l).val.app W u = (d'.allowedSheafMap l).val.app W β :=
    (congrArg (fun m : P.allowedInputSheaf T l ⟶
      Limits.piObj (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) => m.val.app W u) he').symm
  have hInputs := hOld.trans hNew
  have hγ' (i : Fin (P.laws.inputs l).setArity) :
      splittingLabel T c c' ((P.laws.inputs l).setType i) (γ i) t = (β t).val i := by
    let j := (P.laws.inputs l).setType i
    let π := Limits.Pi.π (fun i => B.setCarrier T ((P.laws.inputs l).setType i)) i
    let z := π.val.app W ((d.allowedSheafMap l).val.app W (LocallyConstant.const T.base a))
    have hz : chartLabel c j W z = LocallyConstant.const T.base (γ i) := by
      apply LocallyConstant.ext
      intro p
      exact allowedSheafMap_split_apply P c d l W (LocallyConstant.const T.base a) i p
    have hz' : z = (c.split j).inv.app W (LocallyConstant.const T.base (γ i)) :=
      (FunctorToTypes.hom_inv_id_app_apply _ _ (c.split j) W z).symm.trans
        (congrArg ((c.split j).inv.app W) hz)
    have hπ : z = π.val.app W ((d'.allowedSheafMap l).val.app W β) :=
      congrArg (π.val.app W) hInputs
    have hLabel : chartLabel c' j W (π.val.app W ((d'.allowedSheafMap l).val.app W β)) =
        LocallyConstant.map (fun a : {a // a ∈ d'.allowedLabels l} => a.val i) β := by
      apply LocallyConstant.ext
      intro p
      exact allowedSheafMap_split_apply P c' d' l W β i p
    have hLC : splittingLabel T c c' j (γ i) =
        LocallyConstant.map (fun a : {a // a ∈ d'.allowedLabels l} => a.val i) β :=
      (congrArg (chartLabel c' j W) hz').symm.trans
        ((congrArg (chartLabel c' j W) hπ).trans hLabel)
    exact congrArg (fun q : LocallyConstant T.base (c'.Label j) => q t) hLC
  have ht : (fun i => splittingLabel T c c' ((P.laws.inputs l).setType i) (γ i) t) =
      (β t).val := funext hγ'
  rw [ht]
  exact (β t).property

end SHIGURE.StackQuantities.ResidualCrossSplitting
