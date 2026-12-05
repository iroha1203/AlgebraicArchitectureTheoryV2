import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialQuadraticExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelCategory

/-! # An actual rectangular map that fails primitive preservation

The source is the existing lawful quadratic model over Spec ℤ. The target
is the existing lawful model with rank-two state and zero primitives. The
raw state map includes the structure line in the first named summand;
parameter and value maps are identities. Its quantity square fails at the
affine unit point, so it is not a polynomial change.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.SheafPolynomialPreservationExamples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open SHIGURE.SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The actual rank-one to rank-two state map includes the first named summand. -/
def firstInclusion : line ⟶ RealizationFamilies.Marked.freeModuleSheaf base 2 :=
  SheafOfModules.ιFree (R := base.ringCatSheaf) (⟨0⟩ : ULift (Fin 2))

/-- The native coproduct projection returns the first coordinate of the actual free sheaf. -/
def firstProjection : RealizationFamilies.Marked.freeModuleSheaf base 2 ⟶ line :=
  Sigma.desc (fun j : ULift (Fin 2) => if j.down = 0 then 𝟙 line else 0)

/-- The original first summand is recovered as the whole identity sheaf morphism. -/
theorem firstInclusion_firstProjection : firstInclusion ≫ firstProjection = 𝟙 line := by
  change Sigma.ι (fun _ : ULift (Fin 2) => unitModule base) (⟨0⟩ : ULift (Fin 2)) ≫
    Sigma.desc (fun j : ULift (Fin 2) => if j.down = 0 then 𝟙 line else 0) = 𝟙 line
  rw [Sigma.ι_desc]
  rfl

/-- The independently given rectangular raw maps keep both shared carriers fixed. -/
def rectangularRawMaps : SheafPolynomialCarrierMaps
    (Interpretation.identity theory) quadraticModel (SheafPolynomialBasicExamples.rectangularTarget base)
  | .state => firstInclusion
  | .parameter => 𝟙 _
  | .value => 𝟙 _

/-- Both independent shared components are literally their original sheaf identities. -/
theorem rectangularRawMaps_fixed :
    rectangularRawMaps .parameter = 𝟙 line ∧ rectangularRawMaps .value = 𝟙 line :=
  ⟨rfl, rfl⟩

/-- Hypothetical primitive preservation forces every value of the actual square
operation to vanish, by the native quantity equation and the split state inclusion. -/
private theorem square_zero_of_preserves
    (preserves : SheafPolynomialPreserves (Interpretation.identity theory) quadraticModel
      (SheafPolynomialBasicExamples.rectangularTarget base) rectangularRawMaps)
    (T : Scheme) (g : T ⟶ base) (x : ModulePoint line g) : square.app T g x = 0 := by
  let H : SheafPolynomialHom quadraticModel (SheafPolynomialBasicExamples.rectangularTarget base) :=
    SheafPolynomialHom.ofIdentityChange ⟨rectangularRawMaps, preserves⟩
  have quantity := H.quantity_comm T g () (Assignment.cons x Assignment.empty)
  change (quadraticStructure.toStructure T g).quantity ()
    (Assignment.cons x Assignment.empty) ≫
      (Scheme.Modules.pullback g).map firstInclusion = 0 at quantity
  rw [quadraticStructure_quantity] at quantity
  have failedSquare : square.app T g x ≫ (Scheme.Modules.pullback g).map firstInclusion = 0 :=
    quantity
  calc
    square.app T g x = square.app T g x ≫
        (Scheme.Modules.pullback g).map (firstInclusion ≫ firstProjection) := by
      rw [firstInclusion_firstProjection, CategoryTheory.Functor.map_id, Category.comp_id]
    _ = (square.app T g x ≫ (Scheme.Modules.pullback g).map firstInclusion) ≫
        (Scheme.Modules.pullback g).map firstProjection := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = 0 := by rw [failedSquare, zero_comp]

/-- This actual rectangular raw map fails the new primitive-preservation predicate.
The failure is witnessed by the unit coordinate over ℤ, while the two endpoints
retain their existing rank, degree and original Law proofs. -/
theorem rectangularRawMaps_not_preserves :
    ¬ SheafPolynomialPreserves (Interpretation.identity theory) quadraticModel
      (SheafPolynomialBasicExamples.rectangularTarget base) rectangularRawMaps := by
  intro preserves
  letI : Algebra Γ(base, ⊤) ℤ :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.toRingHom.toAlgebra
  let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent
    chart lineBasis ℤ
  let x : ModulePoint line (sheafAffineAlgebraTest chart ℤ) := e.symm (fun _ => (1 : ℤ))
  have zeroValue : square.app (Spec (.of ℤ)) (sheafAffineAlgebraTest chart ℤ) x = 0 :=
    square_zero_of_preserves preserves _ _ x
  have scalarSquare := square_affine ℤ (fun _ => (1 : ℤ))
  change e (square.app (Spec (.of ℤ)) (sheafAffineAlgebraTest chart ℤ) x) () = (1 : ℤ) ^ 2
    at scalarSquare
  have zeroCoordinate : e (0 : ModulePoint line (sheafAffineAlgebraTest chart ℤ)) = 0 :=
    SymmetricSheafDegreeExamples.affinePointEquiv_zero _ _ _ _ _
  rw [zeroValue, zeroCoordinate] at scalarSquare
  norm_num at scalarSquare

/-- Retain every original total-operation bound while lowering the quantity bound to one. -/
def loweredQuantityBounds : SheafPolynomialDegreeBounds signature :=
  ⟨quadraticBounds.total, fun _ => 1⟩

/-- The single original state argument includes the line in the actual input coproduct. -/
private def stateInputSection : line ⟶
    polynomialInputModule (fun _ : signature.SortType => line) [.state] :=
  Sigma.ι (fun _ : (Σ s, Var ([SortName.state] : List signature.SortType) s) => line)
    ⟨SortName.state, .here⟩

/-- Projection of the included original state position recovers the whole identity map. -/
private theorem stateInputSection_projection :
    stateInputSection ≫ stateProjection [.state] .here = 𝟙 line := by
  classical
  let A := fun _ : (Σ s, Var ([SortName.state] : List signature.SortType) s) => line
  letI : HasBiproduct A := HasBiproduct.of_hasCoproduct _
  simp [stateInputSection, stateProjection, inputCoproductProjection, biproductIso,
    Category.assoc]

/-- Restriction along the original single-input section recovers the actual square
operation on every test scheme and every original line-valued point. -/
private theorem stateInputSection_square :
    (SheafNaturalMap.ofModuleHom stateInputSection).comp (squareInput [.state] .here) =
      square := by
  apply SheafNaturalMap.ext
  intro T g x
  change square.app T g
    ((x ≫ (Scheme.Modules.pullback g).map stateInputSection) ≫
      (Scheme.Modules.pullback g).map (stateProjection [.state] .here)) = square.app T g x
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, stateInputSection_projection,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The existing lawful quadratic structure fails the structure-wide degree predicate
when its quantity bound is lowered to one. Its actual coproduct input retains
its original state position, and linear restriction recovers the degree-two square. -/
theorem quadraticStructure_not_loweredQuantityBounds :
    ¬ quadraticStructure.HasDegreeBounds loweredQuantityBounds := by
  intro bounded
  have quantity : HasSheafDegreeLE
      (polynomialInputModule (fun _ : signature.SortType => line) [.state]) line 1
      (squareInput [.state] .here) := bounded.2 ()
  have restricted := quantity.precomp stateInputSection
    (polynomialInputModule_finiteLocallyFree (fun _ : signature.SortType => line)
      [.state] (fun _ => line_finiteLocallyFree))
    line_finiteLocallyFree line_finiteLocallyFree 1
  rw [stateInputSection_square] at restricted
  exact square_not_hasDegreeLE_one restricted

end SHIGURE.PolynomialRealizations.SheafPolynomialPreservationExamples
