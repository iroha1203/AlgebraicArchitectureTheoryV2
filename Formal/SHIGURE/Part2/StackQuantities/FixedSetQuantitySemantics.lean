import Formal.SHIGURE.Part2.StackQuantities.FixedSetQuantityCoordinates
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityModels
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityAffineGenerators

/-! # The original semantics of fixed-set quantities

The nullary operations retain the original domain names on every
operation-preserving common chart. The translated scalar syntax evaluates
to the original Chapter 5 expressions on those same named generators.
-/

noncomputable section
namespace SHIGURE.StackQuantities

open SHIGURE.Quantities AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open scoped TensorProduct

universe u
variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}} {A : SHIGURE.Structure sig}

/-- On every operation-preserving chart, a named nullary operation reads
back as its original domain element, including on empty tests. -/
theorem fixedSetChart_namedLabel (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T)
    (hc : c.PreservesOperations) (j : L.Quantity) (x : L.Domain j)
    (V : (Over T.base)ᵒᵖ) :
    (c.split j).inv.app V
      (LocallyConstant.const V.unop.left (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i))) =
        LocallyConstant.const V.unop.left x := by
  let B := fixedSetPrimitiveStructure L
  let o : B.setSignature.Symbol := ⟨j, x⟩
  let z : B.setCarrier T j ⟶ piObj (fun i => B.setCarrier T (B.setSignature.input o i)) :=
    Pi.lift (fun i => Fin.elim0 i)
  have h := congrArg (fun m => m.val.app V
    (z.val.app V (LocallyConstant.const V.unop.left x))) (hc o)
  have heq : (c.operationSheaf o).val.app V
      (z.val.app V (LocallyConstant.const V.unop.left x)) =
      (c.split j).inv.app V
        (LocallyConstant.const V.unop.left (c.setMap o (fun i => Fin.elim0 i))) := by
    change (c.split j).inv.app V _ = _
    apply congrArg ((c.split j).inv.app V)
    apply LocallyConstant.ext
    intro y
    change c.setMap o _ = c.setMap o _
    congr 1
    funext i
    exact Fin.elim0 i
  change (c.operationSheaf o).val.app V
    (z.val.app V (LocallyConstant.const V.unop.left x)) =
      LocallyConstant.const V.unop.left x at h
  rw [heq] at h
  exact h

/-- The same operation preservation reads the original domain element
forward as precisely the chart's declared name. -/
theorem fixedSetChart_namedLabel_hom (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T)
    (hc : c.PreservesOperations) (j : L.Quantity) (x : L.Domain j)
    (V : (Over T.base)ᵒᵖ) :
    (c.split j).hom.app V (LocallyConstant.const V.unop.left x) =
      LocallyConstant.const V.unop.left (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) := by
  calc
    _ = (c.split j).hom.app V ((c.split j).inv.app V
        (LocallyConstant.const V.unop.left (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)))) :=
      congrArg ((c.split j).hom.app V) (fixedSetChart_namedLabel L T c hc j x V).symm
    _ = _ := congrFun (congrArg (fun α => α.app V) (c.split j).inv_hom_id) _

/-- The primitive scalar term associated with an actual Chapter 5 expression. -/
def fixedSetExpressionTerm (L : Presentation k A)
    (l : (fixedSetQuantityProblem L).laws.Law) :
    Expression k L.Coordinate →
      ScalarLawTerm (fixedSetPrimitiveStructure L).setSignature
        ((fixedSetQuantityProblem L).laws.inputs l) (fixedSetQuantityProblem L).quantities := by
  intro t
  induction t with
  | scalar a => exact .scalar a
  | quantity x => exact .quantity x.1 (.setGenerator
      (SetInputTerm.primitive (τ := (fixedSetPrimitiveStructure L).setSignature)
        (V := (fixedSetQuantityProblem L).laws.inputs l) x (fun i => Fin.elim0 i)))
  | add t t' ht ht' => exact .add ht ht'
  | neg t ht => exact .neg ht
  | mul t t' ht ht' => exact .mul ht ht'

/-- The translation retains the original left side verbatim. -/
theorem fixedSetExpressionTerm_left (L : Presentation k A)
    (l : (fixedSetQuantityProblem L).laws.Law) :
    (fixedSetQuantityProblem L).laws.left l = fixedSetExpressionTerm L l (L.left l.1 l.2) := rfl

/-- The translation retains the original right side verbatim. -/
theorem fixedSetExpressionTerm_right (L : Presentation k A)
    (l : (fixedSetQuantityProblem L).laws.Law) :
    (fixedSetQuantityProblem L).laws.right l = fixedSetExpressionTerm L l (L.right l.1 l.2) := rfl

/-- The chart coordinate is the original quantity applied to the generator
named by its declared nullary operation. -/
def fixedSetChartCoordinate (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (U : T.base.affineOpens)
    (q : letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
      QuantityCandidate ((fixedSetPrimitiveStructure L).affineOperations
        (fixedSetQuantityProblem_valid L).1 T c U) (fixedSetQuantityProblem L).quantities Γ(T.base, U.1))
    (x : L.Coordinate) : Γ(T.base, U.1) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  exact q (quantityGenerator ((fixedSetPrimitiveStructure L).affineOperations
    (fixedSetQuantityProblem_valid L).1 T c U) (fixedSetQuantityProblem L).quantities x.1
      (Finsupp.single (c.setMap x (fun i => Fin.elim0 i)) 1))

/-- Evaluation of the translated written term is evaluation of the same
finite Chapter 5 expression on the original named chart coordinates. -/
theorem fixedSetExpressionTerm_eval (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (U : T.base.affineOpens)
    (l : (fixedSetQuantityProblem L).laws.Law) (t : Expression k L.Coordinate)
    (q : letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
      QuantityCandidate ((fixedSetPrimitiveStructure L).affineOperations
        (fixedSetQuantityProblem_valid L).1 T c U) (fixedSetQuantityProblem L).quantities Γ(T.base, U.1))
    (R : Type u) [CommRing R] [Algebra Γ(T.base, U.1) R]
    (v : ActualLawInput ((fixedSetPrimitiveStructure L).affineCarriers T c U)
      ((fixedSetQuantityProblem L).laws.inputs l) R) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    letI := ((algebraMap Γ(T.base, U.1) R).comp (algebraMap k Γ(T.base, U.1))).toAlgebra
    (fixedSetExpressionTerm L l t).eval
      ((fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1 T c U)
      ((fixedSetPrimitiveStructure L).affineSetOperations T c U) (fixedSetQuantityProblem L).quantities
      R ((Algebra.linearMap Γ(T.base, U.1) R).comp q) v =
        t.eval (fun x => algebraMap Γ(T.base, U.1) R (fixedSetChartCoordinate L T c U q x)) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  letI := ((algebraMap Γ(T.base, U.1) R).comp (algebraMap k Γ(T.base, U.1))).toAlgebra
  induction t with
  | scalar a => rfl
  | quantity x =>
    simp [fixedSetExpressionTerm, ScalarLawTerm.eval, ModuleInputTerm.eval,
      SetInputTerm.eval, extendedQuantity, fixedSetChartCoordinate,
      PrimitiveStructureOnStack.affineSetOperations, Expression.eval]
    congr 5
    funext i
    exact Fin.elim0 i
  | add t t' ht ht' => exact congrArg₂ (· + ·) ht ht'
  | neg t ht => exact congrArg Neg.neg ht
  | mul t t' ht ht' => exact congrArg₂ (· * ·) ht ht'

/-- Empty original input tuples have the full allowed subset on every chart. -/
def fixedSetCommonLawChart (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) :
    CommonLawSplittingChart (fixedSetQuantityProblem L) T c := ⟨fun _ => Set.univ⟩

/-- The full empty-input chart is the original PUnit input sheaf. -/
theorem fixedSetCommonLawChart_inputs (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) :
    (fixedSetCommonLawChart L T c).PreservesInputs := by
  intro l
  let d := fixedSetCommonLawChart L T c
  let Label := {x // x ∈ d.allowedLabels l}
  let e : PUnit.{u+1} ≃ Label := {
    toFun _ := ⟨fun j => Fin.elim0 j, Set.mem_univ _⟩
    invFun _ := PUnit.unit
    left_inv _ := rfl
    right_inv x := by
      apply Subtype.ext
      funext j
      exact Fin.elim0 j }
  let eP : splitSetPresheaf T.base PUnit.{u+1} ≅ splitSetPresheaf T.base Label := {
    hom := { app U s := s.map e, naturality := by intros; rfl }
    inv := { app U s := s.map e.symm, naturality := by intros; rfl }
    hom_inv_id := by
      apply NatTrans.ext
      funext U s
      apply LocallyConstant.ext
      intro x
      exact e.left_inv ((show LocallyConstant U.unop.left PUnit.{u+1} from s) x)
    inv_hom_id := by
      apply NatTrans.ext
      funext U s
      apply LocallyConstant.ext
      intro x
      exact e.right_inv ((show LocallyConstant U.unop.left Label from s) x) }
  refine ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso eP, ?_⟩
  apply Pi.hom_ext
  intro i
  exact Fin.elim0 i

/-- Chapter 5 equalities on named chart coordinates imply the original
primitive equalities over every coefficient algebra and every input. -/
theorem fixedSetChartLaws_of_holds (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T)
    (d : CommonLawSplittingChart (fixedSetQuantityProblem L) T c) (U : T.base.affineOpens)
    (q : letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
      QuantityCandidate ((fixedSetPrimitiveStructure L).affineOperations
        (fixedSetQuantityProblem_valid L).1 T c U) (fixedSetQuantityProblem L).quantities Γ(T.base, U.1)) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    L.Holds (fun j x => fixedSetChartCoordinate L T c U q ⟨j, x⟩) →
      ((fixedSetQuantityProblem L).laws.instantiate
        ((fixedSetPrimitiveStructure L).affineCarriers T c U)
        ((fixedSetQuantityProblem L).allowedSets T c d U)).UniversallyHolds
        ((fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1 T c U)
        ((fixedSetPrimitiveStructure L).affineSetOperations T c U) (fixedSetQuantityProblem L).quantities q := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  intro h R instR instAlg l v hv
  letI := ((algebraMap Γ(T.base, U.1) R).comp (algebraMap k Γ(T.base, U.1))).toAlgebra
  change ((fixedSetQuantityProblem L).laws.left l).eval _ _ _ R _ v =
    ((fixedSetQuantityProblem L).laws.right l).eval _ _ _ R _ v
  rw [fixedSetExpressionTerm_left, fixedSetExpressionTerm_right,
    fixedSetExpressionTerm_eval, fixedSetExpressionTerm_eval]
  let f : Γ(T.base, U.1) →ₐ[k] R := {
    toRingHom := algebraMap Γ(T.base, U.1) R
    commutes' _ := rfl }
  exact (Expression.eval_map f (fixedSetChartCoordinate L T c U q) (L.left l.1 l.2)).trans
    ((congrArg f (h l.1 l.2)).trans
      (Expression.eval_map f (fixedSetChartCoordinate L T c U q) (L.right l.1 l.2)).symm)

/-- Conversely the primitive Laws on the full empty-input chart recover
every original Chapter 5 equality at the base coefficient ring. -/
theorem fixedSetChartHolds_of_laws (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (U : T.base.affineOpens)
    (q : letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
      QuantityCandidate ((fixedSetPrimitiveStructure L).affineOperations
        (fixedSetQuantityProblem_valid L).1 T c U) (fixedSetQuantityProblem L).quantities Γ(T.base, U.1)) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    ((fixedSetQuantityProblem L).laws.instantiate
      ((fixedSetPrimitiveStructure L).affineCarriers T c U)
      ((fixedSetQuantityProblem L).allowedSets T c (fixedSetCommonLawChart L T c) U)).UniversallyHolds
      ((fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1 T c U)
      ((fixedSetPrimitiveStructure L).affineSetOperations T c U) (fixedSetQuantityProblem L).quantities q →
    L.Holds (fun j x => fixedSetChartCoordinate L T c U q ⟨j, x⟩) := by
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  intro h l x
  let li : (fixedSetQuantityProblem L).laws.Law := ⟨l, x⟩
  let v : ActualLawInput ((fixedSetPrimitiveStructure L).affineCarriers T c U)
      ((fixedSetQuantityProblem L).laws.inputs li) Γ(T.base, U.1) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have e := h Γ(T.base, U.1) li v (Set.mem_univ _)
  change ((fixedSetQuantityProblem L).laws.left li).eval _ _ _ Γ(T.base, U.1) _ v =
    ((fixedSetQuantityProblem L).laws.right li).eval _ _ _ Γ(T.base, U.1) _ v at e
  rw [fixedSetExpressionTerm_left, fixedSetExpressionTerm_right,
    fixedSetExpressionTerm_eval, fixedSetExpressionTerm_eval] at e
  simpa only [li, Algebra.algebraMap_self, RingHom.id_apply] using e

/-- All-test satisfaction is exactly Chapter 5 satisfaction on every
actual restricted affine chart coordinate family. -/
theorem fixedSetOriginalLawsHold_iff_charts (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L) T hD (unitModule T.base)) :
    OriginalLawsHold (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) T q ↔
      ∀ (T' : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
        (f : T' ⟶ T) (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T')
        (U : T'.base.affineOpens), c.PreservesOperations →
        letI := (fixedSetPrimitiveStructure L).affineAlgebra T' U
        L.Holds (fun j x => fixedSetChartCoordinate L T' c U
          (originalCandidateOnChart (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) T' c U
            (restrictOriginalQuantities (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) f q)) ⟨j, x⟩) := by
  constructor
  · intro h T' f c U hc
    exact fixedSetChartHolds_of_laws L T' c U _
      (h T' f c (fixedSetCommonLawChart L T' c) U hc (fixedSetCommonLawChart_inputs L T' c))
  · intro h T' f c d U hc hd
    exact fixedSetChartLaws_of_holds L T' c d U _ (h T' f c U hc)

/-- The scalar readout is evaluation of the original sheaf map on its
actual named free generator, restricted to the specified affine open. -/
theorem fixedSetQuantityHomEquiv_section (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (j : L.Quantity)
    (q : originalQuantityTypeSheaf (fixedSetPrimitiveStructure L)
      ((fixedSetQuantityProblem L).quantities.type j) T hD ⟶ unitModule T.base)
    (x : L.Domain j) (U : T.base.affineOpens) :
    (fixedSetQuantityHomEquiv L T hD j q x).val (op U.1) =
      (q.val.app (op U.1))
        (((fixedSetQuantityTypeIso L T hD j).inv.val.app (op U.1))
          ((SheafOfModules.freeSection (R := T.base.ringCatSheaf) x).val (op U.1))) := by
  let e := fixedSetQuantityTypeIso L T hD j
  have h := SheafOfModules.freeHomEquiv_comp_apply
    (𝟙 (splitFreeModule T.base (L.Domain j))) (e.inv ≫ q) x
  erw [Category.id_comp] at h
  change (fixedSetQuantityHomEquiv L T hD j q x).val (op U.1) = _
  have heq : fixedSetQuantityHomEquiv L T hD j q x =
      (unitModule T.base).freeHomEquiv (e.inv ≫ q) x := by
    change (unitModule T.base).freeHomEquiv (e.inv ≫ q ≫ 𝟙 _) x = _
    rw [Category.comp_id]
  rw [heq]
  exact congrArg (fun s => s.val (op U.1)) h

/-- A named chart quantity is evaluated through the original cokernel
projection, with the original affine generator comparison. -/
theorem fixedSetChartCoordinate_original (L : Presentation k A)
    (T : CoGrothendieck (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
    (c : CommonSplittingChart (fixedSetPrimitiveStructure L) T) (U : T.base.affineOpens)
    (hD : ∀ j, ((fixedSetPrimitiveStructure L).setCarrier T j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues (fixedSetQuantityProblem L) T hD (unitModule T.base))
    (j : L.Quantity) (x : L.Domain j) :
    letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
    fixedSetChartCoordinate L T c U
      (originalCandidateOnChart (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L) T c U q) ⟨j, x⟩ =
    (q j).val.app (op U.1)
      ((cokernel.π ((fixedSetPrimitiveStructure L).sheafLinearExpression T c.carriers_locallySplit
        ((fixedSetQuantityProblem L).quantities.type j).differential)).val.app (op U.1)
          ((fixedSetPrimitiveStructure L).affineTypeEquiv (fixedSetQuantityProblem_valid L).1 T c U
            ((fixedSetQuantityProblem L).quantities.type j).generators
              (Finsupp.single (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) 1))) := by
  classical
  letI := (fixedSetPrimitiveStructure L).affineAlgebra T U
  let maps := fun j => ((q j).val.app (op U.1)).hom.comp
    ((fixedSetPrimitiveStructure L).quantityTypeAffineIso
      (fixedSetQuantityProblem_valid L).1 T c U
        ((fixedSetQuantityProblem L).quantities.type j)).hom.hom
  let z := (((fixedSetQuantityProblem L).quantities.type j).differential.eval
    ((fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1 T c U)).range.mkQ
      (Finsupp.single (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) 1)
  change (DFinsupp.lsum Γ(T.base, U.1) maps) (DFinsupp.single j z) = _
  rw [DFinsupp.lsum_single]
  change (q j).val.app (op U.1)
      (((fixedSetPrimitiveStructure L).quantityTypeAffineIso (fixedSetQuantityProblem_valid L).1 T c U
        ((fixedSetQuantityProblem L).quantities.type j)).hom
          ((((fixedSetQuantityProblem L).quantities.type j).differential.eval
            ((fixedSetPrimitiveStructure L).affineOperations (fixedSetQuantityProblem_valid L).1 T c U)).range.mkQ
              (Finsupp.single (c.setMap ⟨j, x⟩ (fun i => Fin.elim0 i)) 1))) = _
  rw [ResidualComparisons.quantityTypeAffineIso_mkQ]

end SHIGURE.StackQuantities
