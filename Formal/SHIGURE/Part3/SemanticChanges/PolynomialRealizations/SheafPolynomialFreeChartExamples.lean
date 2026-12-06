import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPreservationExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges

/-! # The original quadratic model through actual free-chart reconstruction

The existing three-sort quadratic model, its written required equation,
its nullary parameter and its independent quantity remain unchanged.
Both coefficient rings use the whole model correspondence. The original
degree and preservation counterexamples are read on the recovered models.

## Implementation notes

Only the actual free frames and the numerical presentation of the existing
bounds are supplied here. Neither primitive operations nor model Laws are
defined again. The extracted quantity is read at its formal generic input.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialFreeChartExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open ActualModelExamples SheafPolynomialQuadraticExamples
open SHIGURE.SemanticChanges
open scoped Matrix

/-- The original required Law, retained as the same literal typed equation. -/
def requiredEquation : ActualPolynomialEquation signature :=
  ⟨[.state], .state, quantityTerm, mixAtZero⟩

/-- The original singleton family of required equations. -/
def equations : Unit → ActualPolynomialEquation signature := fun _ => requiredEquation

/-- The equation presentation is exactly the original actual theory. -/
theorem equationTheory_eq : equationTheory equations = theory := rfl

/-- Both original nonlinear primitives retain degree two and the other primitives retain degree zero. -/
def bounds : PrimitiveDegreeBounds signature :=
  ⟨quadraticBounds.total, quadraticBounds.quantity⟩

/-- The primitive numerical presentation gives exactly the original sheaf degree data. -/
theorem bounds_toSheaf : bounds.toSheaf = quadraticBounds := rfl

/-- The native singleton coproduct frames the existing actual structure line at every original sort. -/
def frames (s : signature.SortType) :
    RealizationFamilies.Marked.freeModuleSheaf base 1 ≅ quadraticModel.str.carrier s :=
  coproductUniqueIso (fun _ : ULift (Fin 1) => unitModule base)

/-- The actual singleton frame sends each named basis section to the original unit section. -/
private theorem framedBasis_apply (s : signature.SortType) (j : ULift (Fin 1)) :
    freeChartCarrierBasis (fun _ => 1) quadraticModel.str.carrier frames s j =
      (1 : base.presheaf.obj (op ⊤)) := by
  classical
  rw [freeChartCarrierBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    freePolynomialCarrierBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (frames s).hom.val.app (op ⊤)
    ((freeModuleSheafSectionsEquiv base ⊤ 1).symm (Pi.single j.down 1)) =
      (1 : base.presheaf.obj (op ⊤))
  rw [← freeModuleSheafSectionsEquiv_ιFree base ⊤ 1 j.down 1, LinearEquiv.symm_apply_apply]
  have comp := (colimit.isColimit (Discrete.functor (fun _ : ULift (Fin 1) => unitModule base))).comp_coconePointUniqueUpToIso_hom
    (colimitCoconeOfUnique (fun _ : ULift (Fin 1) => unitModule base)).isColimit (Discrete.mk j)
  change SheafOfModules.ιFree j ≫ (frames s).hom = 𝟙 line at comp
  exact congrArg (fun h : line ⟶ line => h.val.app (op ⊤) (1 : base.presheaf.obj (op ⊤))) comp

/-- The frame coordinates coincide with the original singleton scalar coordinate on every algebra-valued point. -/
private theorem framedPoint_coordinate (s : signature.SortType) (S : Type) [CommRing S]
    [Algebra (base.presheaf.obj (op ⊤)) S] (x : ModulePoint line (sheafAffineAlgebraTest chart S)) :
    freeChartCarrierPointEquiv (fun _ => 1) quadraticModel.str.carrier frames S s x 0 =
      sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S x () := by
  classical
  letI : DecidableEq (ULift (Fin 1)) := Classical.decEq _
  letI : DecidableEq Unit := Classical.decEq _
  have matrixEq : LinearMap.toMatrix
      (freeChartCarrierBasis (fun _ => 1) quadraticModel.str.carrier frames s) lineBasis
      (((𝟙 line : line ⟶ line).val.app (op ⊤)).hom) =
      fun (_ : Unit) (_ : ULift (Fin 1)) => (1 : base.presheaf.obj (op ⊤)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change lineBasis.repr
      (freeChartCarrierBasis (fun _ => 1) quadraticModel.str.carrier frames s j) i = 1
    rw [framedBasis_apply]
    exact Module.Basis.singleton_repr Unit _ 1 i
  have h := congrFun (affinePolynomialModuleMap_point (𝟙 line)
    line_finiteLocallyFree.quasiCoherent line_finiteLocallyFree.quasiCoherent chart
    (freeChartCarrierBasis (fun _ => 1) quadraticModel.str.carrier frames s) lineBasis S x) ()
  change sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
      (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest chart S)).map (𝟙 line)) () =
    ((LinearMap.toMatrix (freeChartCarrierBasis (fun _ => 1) quadraticModel.str.carrier frames s)
      lineBasis (((𝟙 line : line ⟶ line).val.app (op ⊤)).hom)).map
        (algebraMap (base.presheaf.obj (op ⊤)) S) *ᵥ
      sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart
        (freeChartCarrierBasis (fun _ => 1) quadraticModel.str.carrier frames s) S x) () at h
  rw [matrixEq, CategoryTheory.Functor.map_id, Category.comp_id] at h
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_one, one_mul,
    Fintype.sum_unique] using h.symm

/-- The independently extracted model over the actual global section ring retains the original theory. -/
def chartModel : NaturalModel (base.presheaf.obj (op ⊤)) (equationTheory equations) (fun _ => 1) :=
  SheafPolynomialModel.toChartNaturalModel (X := base) (T := equationTheory equations)
    (rank := fun _ => 1) bounds quadraticModel frames

/-- Extraction preserves the original bounds on both nonlinear primitive families. -/
theorem chartModel_bounded : chartModel.val.HasDegreeBounds bounds :=
  SheafPolynomialModel.toChartNaturalModel_bounded (X := base) (T := equationTheory equations)
    (rank := fun _ => 1) bounds quadraticModel frames

/-- The model transported through the actual global-sections isomorphism has coefficients over the original integers. -/
def integerModel : NaturalModel ℤ (equationTheory equations) (fun _ => 1) :=
  SheafPolynomialModel.toSpecNaturalModel (R := ℤ) (T := equationTheory equations)
    (rank := fun _ => 1) bounds quadraticModel frames

/-- Integer coefficient transport preserves every original numerical bound. -/
theorem integerModel_bounded : integerModel.val.HasDegreeBounds bounds :=
  SheafPolynomialModel.toSpecNaturalModel_bounded (R := ℤ) (T := equationTheory equations)
    (rank := fun _ => 1) bounds quadraticModel frames

/-- The chart inverse reconstructs the actual original carrier family, rather than replacing its model presentation. -/
def recoveredChartModel : SheafPolynomialModel base (equationTheory equations) (fun _ => 1) bounds.toSheaf :=
  NaturalModel.toSheafOnCarriers (fun _ => 1) equations chartModel bounds chartModel_bounded
    quadraticModel.str.carrier frames

/-- The chart inverse recovers the whole original quadratic model and its all-test required Law. -/
theorem recoveredChartModel_eq : recoveredChartModel = quadraticModel :=
  SheafPolynomialModel.freeChart_roundtrip (fun _ => 1) equations bounds quadraticModel frames

/-- Re-extracting the chart reconstruction recovers the entire independently extracted model. -/
theorem recoveredChartModel_extract :
    SheafPolynomialModel.toChartNaturalModel (X := base) (T := equationTheory equations)
      (rank := fun _ => 1) bounds recoveredChartModel frames = chartModel :=
  NaturalModel.freeChart_roundtrip (fun _ => 1) equations chartModel bounds chartModel_bounded
    quadraticModel.str.carrier frames

/-- Inverse scalar transport reconstructs the existing actual carriers from the integer model. -/
def recoveredIntegerModel : SheafPolynomialModel base (equationTheory equations) (fun _ => 1) bounds.toSheaf :=
  NaturalModel.toSpecSheafOnCarriers (fun _ => 1) equations integerModel bounds integerModel_bounded
    quadraticModel.str.carrier frames

/-- The integer coefficient inverse recovers the same whole actual model on every original test scheme. -/
theorem recoveredIntegerModel_eq : recoveredIntegerModel = quadraticModel :=
  SheafPolynomialModel.specFreeChart_roundtrip (fun _ => 1) equations bounds quadraticModel frames

/-- Integer extraction after reconstruction recovers the entire original integer natural model. -/
theorem recoveredIntegerModel_extract :
    SheafPolynomialModel.toSpecNaturalModel (R := ℤ) (T := equationTheory equations)
      (rank := fun _ => 1) bounds recoveredIntegerModel frames = integerModel :=
  NaturalModel.specFreeChart_roundtrip (fun _ => 1) equations integerModel bounds integerModel_bounded
    quadraticModel.str.carrier frames

/-- Every coefficient algebra satisfies exactly the original required Law after extraction. -/
theorem chartModel_laws (S : Type) [CommRing S] [Algebra (base.presheaf.obj (op ⊤)) S] :
    theory.Holds (chartModel.val.toStructure S) := chartModel.property S

/-- The actual chart model's quantity coordinate is read before specializing any concrete model or assignment. -/
private theorem extractedQuantity_coordinates {X : Scheme} [IsAffine X] {T : Theory}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s)
    (S : Type) [CommRing S] [Algebra (X.presheaf.obj (op ⊤)) S]
    (q : T.signature.Quantity)
    (xs : Assignment (fun s => ModulePoint (A.str.carrier s)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) (T.signature.quantityArity q).inputs)
    (j : Fin (rank (T.signature.quantityArity q).output)) :
    ((SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := rank) d A frame).val.quantity q).app S
        (assignmentCoordinatesEquiv rank S _
          (xs.map (fun s => freeChartCarrierPointEquiv rank A.str.carrier frame S s))) ⟨j⟩ =
      freeChartCarrierPointEquiv rank A.str.carrier frame S (T.signature.quantityArity q).output
        ((A.str.toStructure (Spec (.of S))
          (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).quantity q xs) j := by
  rw [SheafPolynomialModel.toChartNaturalModel_val (X := X) (T := T) (rank := rank) d A frame]
  exact (freeChartPrimitiveEquiv_assignment rank A.str.carrier frame
    (T.signature.quantityArity q).inputs (T.signature.quantityArity q).output (d.quantity q)
      ⟨A.str.quantity q, A.bounded.2 q⟩ S xs j).symm

/-- Extraction reads the original nonlinear quantity on every coefficient algebra, including its formal generic input. -/
theorem chartModel_quantity (S : Type) [CommRing S] [Algebra (base.presheaf.obj (op ⊤)) S]
    (x : InputCoordinate (fun _ : signature.SortType => 1) [.state] → S) :
    (chartModel.val.quantity ()).app S x ⟨0⟩ = x ⟨⟨.state, .here⟩, 0⟩ ^ 2 := by
  let xs := (freeChartAssignmentPointEquiv (sig := signature) (fun _ => 1)
    quadraticModel.str.carrier frames [SortName.state] S).symm x
  have coords : assignmentCoordinatesEquiv (sig := signature) (fun _ => 1) S [SortName.state]
      (xs.map (fun s => freeChartCarrierPointEquiv (fun _ => 1) quadraticModel.str.carrier frames S s)) = x := by
    exact (freeChartAssignmentPointEquiv_apply (sig := signature) (fun _ => 1)
      quadraticModel.str.carrier frames [SortName.state] S xs).symm.trans
        (Equiv.apply_symm_apply _ x)
  have stateRead : sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
      chart lineBasis S (xs.get .here) () = x ⟨⟨.state, .here⟩, 0⟩ :=
    (framedPoint_coordinate .state S (xs.get .here)).symm.trans
      (congrFun coords (⟨⟨SortName.state, .here⟩, 0⟩ :
        InputCoordinate (sig := signature) (fun _ => 1) [SortName.state]))
  have inputEq := congrArg
    (fun a : InputCoordinate (sig := signature) (fun _ => 1) [SortName.state] → S =>
      (chartModel.val.quantity ()).app S a ⟨0⟩) coords
  have squareRead := square_affine S
    (sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S (xs.get .here))
  rw [Equiv.symm_apply_apply] at squareRead
  calc
    (chartModel.val.quantity ()).app S x ⟨0⟩ =
        (chartModel.val.quantity ()).app S
          (assignmentCoordinatesEquiv (sig := signature) (fun _ => 1) S [SortName.state]
            (xs.map (fun s => freeChartCarrierPointEquiv (fun _ => 1)
              quadraticModel.str.carrier frames S s))) ⟨0⟩ := inputEq.symm
    _ =
        freeChartCarrierPointEquiv (fun _ => 1) quadraticModel.str.carrier frames S .state
          ((quadraticStructure.toStructure (Spec (.of S)) (sheafAffineAlgebraTest chart S)).quantity () xs) 0 :=
      extractedQuantity_coordinates (X := base) (T := equationTheory equations) (rank := fun _ => 1)
        bounds quadraticModel frames S () xs 0
    _ = sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
        (square.app _ _ (xs.get .here)) () := by
      have quantityValue := quadraticStructure_quantity (Spec (.of S)) (sheafAffineAlgebraTest chart S) xs
      have pointValue := congrArg
        (fun p : ModulePoint line (sheafAffineAlgebraTest chart S) =>
          freeChartCarrierPointEquiv (sig := signature) (fun _ => 1)
            quadraticModel.str.carrier frames S SortName.state p 0) quantityValue
      exact pointValue.trans (framedPoint_coordinate SortName.state S (square.app _ _ (xs.get .here)))
    _ = (sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
        chart lineBasis S (xs.get .here) ()) ^ 2 := squareRead
    _ = x ⟨⟨.state, .here⟩, 0⟩ ^ 2 := congrArg (fun a => a ^ 2) stateRead

/-- The extracted quantity coefficient is the actual formal polynomial X², not merely a function on integer points. -/
theorem chartModel_quantity_coefficient :
    chartModel.val.coefficients.quantity () 0 =
      (MvPolynomial.X ⟨⟨SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (fun _ : signature.SortType => 1) [.state])
          (base.presheaf.obj (op ⊤))) ^ 2 :=
  chartModel_quantity _ MvPolynomial.X

/-- The existing abstract coefficient transport reads a single quantity without expanding a concrete model. -/
private theorem quantityCoefficient_baseChange {R R' : Type} [CommRing R] [CommRing R']
    (A : NaturalStructure R signature (fun _ => 1)) (f : R →+* R') :
    (A.baseChange f).coefficients.quantity () 0 = MvPolynomial.map f (A.coefficients.quantity () 0) := by
  rw [NaturalStructure.coefficients_baseChange]
  rfl

/-- Whole model equality transports the coefficient projection before any concrete primitive is unfolded. -/
private theorem modelQuantityCoefficient_eq {R : Type} [CommRing R]
    (A B : NaturalModel R (equationTheory equations) (fun _ => 1)) (same : A = B) :
    A.val.coefficients.quantity () 0 = B.val.coefficients.quantity () 0 :=
  congrArg (fun N : NaturalModel R (equationTheory equations) (fun _ => 1) =>
    N.val.coefficients.quantity () 0) same

/-- The existing independent model scalar transport has the same abstract quantity coefficient transport. -/
private theorem modelQuantityCoefficient_baseChange {R R' : Type} [CommRing R] [CommRing R']
    (A : NaturalModel R (equationTheory equations) (fun _ => 1)) (f : R →+* R') :
    (A.baseChange f).val.coefficients.quantity () 0 = MvPolynomial.map f (A.val.coefficients.quantity () 0) := by
  rw [NaturalModel.baseChange_val]
  exact quantityCoefficient_baseChange A.val f

/-- Scalar normalization transports the same extracted quadratic coefficient to the original integer ring. -/
theorem integerModel_quantity_coefficient :
    integerModel.val.coefficients.quantity () 0 =
      (MvPolynomial.X ⟨⟨SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (fun _ : signature.SortType => 1) [.state]) ℤ) ^ 2 := by
  let e := (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv
  have modelEq : integerModel = chartModel.baseChange e.toRingHom :=
    SheafPolynomialModel.toSpecNaturalModel_eq_baseChange (R := ℤ) (T := equationTheory equations)
      (rank := fun _ => 1) bounds quadraticModel frames
  calc
    integerModel.val.coefficients.quantity () 0 =
        (chartModel.baseChange e.toRingHom).val.coefficients.quantity () 0 :=
      modelQuantityCoefficient_eq integerModel (chartModel.baseChange e.toRingHom) modelEq
    _ = MvPolynomial.map e.toRingHom (chartModel.val.coefficients.quantity () 0) :=
      modelQuantityCoefficient_baseChange chartModel e.toRingHom
    _ = MvPolynomial.map e.toRingHom
        ((MvPolynomial.X ⟨⟨SortName.state, .here⟩, 0⟩ :
          MvPolynomial (InputCoordinate (fun _ : signature.SortType => 1) [.state])
            (base.presheaf.obj (op ⊤))) ^ 2) :=
      congrArg (MvPolynomial.map e.toRingHom) chartModel_quantity_coefficient
    _ = _ := by rw [map_pow, MvPolynomial.map_X]

/-- Whole-model equality gives heterogeneous equality of the original test quantity functions. -/
private theorem testQuantities_heq
    (A B : SheafPolynomialModel base theory (fun _ => 1) quadraticBounds) (same : A = B)
    (T : Scheme) (g : T ⟶ base) :
    HEq (A.str.toStructure T g).quantity (B.str.toStructure T g).quantity := by
  cases same
  rfl

/-- Actual preservation transports through whole endpoint equalities together with the entire raw family. -/
private theorem preserves_congr {m n : theory.signature.SortType → ℕ}
    {d e : SheafPolynomialDegreeBounds theory.signature}
    {A A' : SheafPolynomialModel base theory m d} {B B' : SheafPolynomialModel base theory n e}
    (sameA : A = A') (sameB : B = B')
    (H : SheafPolynomialCarrierMaps (Interpretation.identity theory) A B)
    (K : SheafPolynomialCarrierMaps (Interpretation.identity theory) A' B') (maps : HEq H K) :
    SheafPolynomialPreserves (Interpretation.identity theory) A B H ↔
      SheafPolynomialPreserves (Interpretation.identity theory) A' B' K := by
  cases sameA
  cases sameB
  cases eq_of_heq maps
  rfl

/-- The reconstructed actual quantity reads its scalar value in the original singleton basis. -/
def recoveredQuantityCoordinate (S : Type) [CommRing S] [Algebra (base.presheaf.obj (op ⊤)) S]
    (x : S) : S :=
  sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
    ((recoveredIntegerModel.str.toStructure (Spec (.of S)) (sheafAffineAlgebraTest chart S)).quantity ()
      (Assignment.cons ((sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
        chart lineBasis S).symm (fun _ => x)) Assignment.empty)) ()

/-- Whole-model recovery reads the original actual quadratic quantity on every coefficient algebra. -/
theorem recoveredQuantityCoordinate_eq (S : Type) [CommRing S]
    [Algebra (base.presheaf.obj (op ⊤)) S] (x : S) :
    recoveredQuantityCoordinate S x = x ^ 2 := by
  unfold recoveredQuantityCoordinate
  rw [eq_of_heq (testQuantities_heq recoveredIntegerModel quadraticModel recoveredIntegerModel_eq
    (Spec (.of S)) (sheafAffineAlgebraTest chart S))]
  change sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis S
    ((quadraticStructure.toStructure (Spec (.of S)) (sheafAffineAlgebraTest chart S)).quantity () _) () = _
  rw [quadraticStructure_quantity]
  exact square_affine S (fun _ => x)

/-- The formal generic test reads X² from the actual quantity after both scalar transports and reconstruction. -/
theorem recoveredQuantity_generic :
    recoveredQuantityCoordinate (MvPolynomial Unit (base.presheaf.obj (op ⊤))) (MvPolynomial.X ()) =
      (MvPolynomial.X () : MvPolynomial Unit (base.presheaf.obj (op ⊤))) ^ 2 :=
  recoveredQuantityCoordinate_eq _ _

/-- The original degree-one failure survives the new whole model bridge. -/
theorem recoveredIntegerModel_not_loweredQuantityBounds :
    ¬ recoveredIntegerModel.str.HasDegreeBounds SheafPolynomialPreservationExamples.loweredQuantityBounds := by
  rw [recoveredIntegerModel_eq]
  exact SheafPolynomialPreservationExamples.quadraticStructure_not_loweredQuantityBounds

/-- The same actual rectangular raw family still fails preservation after whole-model reconstruction. -/
theorem recoveredIntegerModel_rectangular_not_preserves :
    ¬ SheafPolynomialPreserves (Interpretation.identity theory) recoveredIntegerModel
      (SheafPolynomialBasicExamples.rectangularTarget base)
      SheafPolynomialPreservationExamples.rectangularRawMaps := by
  intro preserves
  exact SheafPolynomialPreservationExamples.rectangularRawMaps_not_preserves
    ((preserves_congr recoveredIntegerModel_eq rfl
      SheafPolynomialPreservationExamples.rectangularRawMaps
      SheafPolynomialPreservationExamples.rectangularRawMaps HEq.rfl).1 preserves)

/-- The reconstructed whole model retains the same noninvertible actual state change. -/
def recoveredCollapseChange : SheafPolynomialChange (Interpretation.identity theory)
    recoveredIntegerModel recoveredIntegerModel :=
  ⟨collapseMaps, by
    exact (preserves_congr recoveredIntegerModel_eq recoveredIntegerModel_eq collapseMaps collapseMaps
      HEq.rfl).2 collapse_preserves⟩

/-- The actual parameter sheaf remains fixed by the recovered change. -/
theorem recoveredCollapseChange_parameter : recoveredCollapseChange.onSort .parameter = 𝟙 line := rfl

/-- The actual value sheaf remains fixed by the recovered change. -/
theorem recoveredCollapseChange_value : recoveredCollapseChange.onSort .value = 𝟙 line := rfl

/-- The actual state collapse remains noninjective after reconstruction. -/
theorem recoveredCollapseChange_not_injective :
    ¬ Function.Injective
      ((recoveredCollapseChange.toPrimitiveChange base (𝟙 base)).comparison.onSort .state) :=
  collapseChange_not_injective

/-- The new whole all-H correspondence consumes the existing nonlinear actual state collapse. -/
def chartCollapseChange : NaturalLinearPrimitiveChange (Interpretation.identity theory) chartModel chartModel :=
  freeChartChangeEquiv (X := base) (S := theory) (T := theory)
    (m := fun _ => 1) (n := fun _ => 1) bounds bounds quadraticModel quadraticModel frames frames
    (Interpretation.identity theory) collapseChange

/-- The whole all-H inverse recovers every component of the original actual change. -/
theorem chartCollapseChange_roundtrip :
    (freeChartChangeEquiv (X := base) (S := theory) (T := theory)
      (m := fun _ => 1) (n := fun _ => 1) bounds bounds quadraticModel quadraticModel frames frames
      (Interpretation.identity theory)).symm chartCollapseChange = collapseChange := by
  unfold chartCollapseChange
  exact (freeChartChangeEquiv (X := base) (S := theory) (T := theory)
    (m := fun _ => 1) (n := fun _ => 1) bounds bounds quadraticModel quadraticModel frames frames
    (Interpretation.identity theory)).symm_apply_apply collapseChange

/-- Whole all-H recovery retains both independent actual shared identities. -/
theorem chartCollapseChange_roundtrip_fixed :
    ((freeChartChangeEquiv (X := base) (S := theory) (T := theory)
      (m := fun _ => 1) (n := fun _ => 1) bounds bounds quadraticModel quadraticModel frames frames
      (Interpretation.identity theory)).symm chartCollapseChange).onSort .parameter = 𝟙 line ∧
    ((freeChartChangeEquiv (X := base) (S := theory) (T := theory)
      (m := fun _ => 1) (n := fun _ => 1) bounds bounds quadraticModel quadraticModel frames frames
      (Interpretation.identity theory)).symm chartCollapseChange).onSort .value = 𝟙 line := by
  rw [chartCollapseChange_roundtrip]
  exact ⟨collapseChange_parameter, collapseChange_value⟩

/-- Whole all-H recovery retains the original noninjective state component. -/
theorem chartCollapseChange_roundtrip_not_injective :
    ¬ Function.Injective
      ((((freeChartChangeEquiv (X := base) (S := theory) (T := theory)
        (m := fun _ => 1) (n := fun _ => 1) bounds bounds quadraticModel quadraticModel frames frames
        (Interpretation.identity theory)).symm chartCollapseChange).toPrimitiveChange
          base (𝟙 base)).comparison.onSort .state) := by
  rw [chartCollapseChange_roundtrip]
  exact collapseChange_not_injective

end SHIGURE.PolynomialRealizations.SheafPolynomialFreeChartExamples
