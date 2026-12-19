import Formal.SHIGURE.Part5.Transport.CompatibilityProper
import Formal.SHIGURE.Part5.Transport.CompatibilityInterface
import Formal.SHIGURE.Part5.Transport.CompatibilityValueSquare

/-!
# 構成14.10c　実際の意味図式と原始値での適用

## Implementation notes

第8章の二頂点の許容記録とその全実行図式を固定する。観測を外す制限と、整数から二元体への
非平坦な係数変更を、保持パラメータから計算した値と図式の同定の両方に適用する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
open Restriction.Example RichProperWholeFixture MvPolynomial
namespace Example

/-- 保持する同じ一座標の式。 -/
def input : Inputs (single finiteSpec) 1 := fun _ _ => X parameterCoordinate

/-- この入力を二倍する非定数の最終演算。 -/
def twice : Fin 1 → MvPolynomial (Fin 1) ℤ := fun j => X j + X j

/-- 保持パラメータに演算を施した後の値は二元体への像と一致する。 -/
theorem evaluation :
    evaluate twice (read (smaller proper) (selectedInputs proper input (fun _ _ => kept))
      ((Restriction.select proper (ZMod 2)).obj ((send (single finiteSpec) properReduction).obj
        record))) =
    values properReduction.toRingHom (evaluate twice (read (single finiteSpec) input record)) :=
  evaluate_select_map proper input (fun _ _ => kept) twice properReduction record

/-- 二元体ではこの値の零条件が成立するが、元の整数では成立しない。 -/
theorem not_reflected :
    evaluate twice (read (single finiteSpec) input record) 0 ≠ 0 ∧
    evaluate twice (read (smaller proper) (selectedInputs proper input (fun _ _ => kept))
      ((Restriction.select proper (ZMod 2)).obj ((send (single finiteSpec) properReduction).obj
        record))) 0 = 0 := by
  rw [evaluation]
  have h : read (single finiteSpec) input record 0 = 1 :=
    sub_eq_zero.mp (by
      let x : IndexedDiagramCandidate (single finiteSpec).spec ℤ := record
      have e := x.2.equations ()
      change aeval (show finiteSpec.Coordinate → ℤ from x.2.data.coordinates)
        ((X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ) -
          (1 : MvPolynomial finiteSpec.Coordinate ℤ)) = 0 at e
      rw [map_sub,map_one] at e
      exact e)
  have e : evaluate twice (read (single finiteSpec) input record) 0 = 1 + 1 := by
    change aeval _ (X (0 : Fin 1) + X 0 : MvPolynomial (Fin 1) ℤ) = _
    rw [map_add,aeval_X,h]
  change _ ∧ properReduction (evaluate twice (read (single finiteSpec) input record) 0) = 0
  rw [e,map_add,map_one]
  decide

/-- 観測を含む全実行図式を固定する。 -/
def model : Native (single finiteSpec) ℤ := (realize (single finiteSpec) ℤ).obj record

/-- 恒等同定は恒等翻訳上にある。 -/
theorem over (j : (single finiteSpec).shape.Execution) :
    ((Iso.refl (𝟭 _ ⋙ diagram (single finiteSpec) model)).hom.app j).base =
      (single finiteSpec).original.theory.map (𝟙 model.1) j.as :=
  ((single finiteSpec).original.theory.map_id model.1 j.as).symm

/-- 全実行図式の同定を輸送してから観測を除くと、除いてから輸送した同定になる。 -/
theorem fixed :
    let i := 𝟭 (single finiteSpec).shape.Execution
    let α := Iso.refl (i ⋙ diagram (single finiteSpec) model)
    let g := 𝟙 model.1
    HEq (External.restrictIso proper i
        (x := (move (single finiteSpec) properReduction).obj model)
        (y := (move (single finiteSpec) properReduction).obj model)
        g (External.changeIso i α properReduction)
        (External.changeIso_base i g α over properReduction))
      (External.changeIso (D := smaller proper) i
        (External.restrictIso proper i g α over) properReduction) :=
  External.restrictIso_change_heq proper (𝟭 _) (x := model) (y := model)
    (𝟙 model.1) (Iso.refl _) over properReduction

end Example


end Compatibility
end SHIGURE.Transport.Constraint
