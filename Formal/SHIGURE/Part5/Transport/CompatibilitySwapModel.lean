import Formal.SHIGURE.Part5.Transport.CompatibilityPointLaws
import Formal.SHIGURE.Part5.Transport.CompatibilitySwap

/-!
# 構成14.10c　二つの自由加群と固定同定

## Implementation notes

両側の各 sort に整数の一次元自由加群を取り、ラベル変更に沿う恒等行列を置く。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open Reduct.Lines PolynomialSupportedTerminals.OmittedLawQuotient
namespace Swap
/-- 二つの一次元担体。 -/
def lines (i : Index) : NaturalModels ℤ ((original family).obj i).obj :=
  ⟨fun _ => 1, ⟨⟨(fun f => nomatch f), (fun q => nomatch q)⟩, fun _ _ _ l => nomatch l.val⟩⟩

/-- ラベルを付け替える際に値をそのまま渡す。 -/
def along {i j : Index} (f : i ⟶ j) :
    NaturalLinearPrimitiveChange (family.rep f)
      (lines i).2 (lines j).2 :=
  ⟨fun _ => { app := fun _ _ _ => LinearMap.id, naturality := fun _ _ _ => rfl },
    fun _ _ _ => {
      total f := nomatch f
      relation r := nomatch r
      partialDomain p := nomatch p
      partialValue p := nomatch p
      quantity q := nomatch q }⟩

/-- 同定を含む元の全圏の射。 -/
def edge {i j : Index} (f : i ⟶ j) :
    (⟨(original family).obj i, lines i⟩ : TotalCategory (polynomialTotalSemantics ℤ)) ⟶
      ⟨(original family).obj j, lines j⟩ :=
  ⟨(original family).map f, naturalChangeHomEquiv (family.rep f) _ _ (along f)⟩

/-- 全ての係数代数で座標は変わらない。 -/
theorem edge_points {i j : Index} (f : i ⟶ j) (L : Type) [CommRing L] [Algebra ℤ L]
    (s : Bool) (x : Fin 1 → L) :
    PolynomialIndexedPoints.map L (edge f) ⟨s,x⟩ = ⟨flipAt j (flipAt i s),x⟩ := rfl

/-- 同定とその逆を含む全図式。 -/
def sample : Row ℤ (original family) :=
  ofActions (B := original family) lines edge (fun _ => rfl)
    (by
      intro i L _ _ p
      rcases p with ⟨s,x⟩
      exact congrArg (fun a : Bool => (⟨a,x⟩ : Σ _ : Bool, Fin 1 → L)) (flip_twice i s))
    (by
      intro i j l f g L _ _ p
      rcases p with ⟨s,x⟩
      exact congrArg (fun a : Bool => (⟨flipAt l a,x⟩ : Σ _ : Bool, Fin 1 → L))
        (flip_twice j (flipAt i s)).symm)

end Swap
end SHIGURE.Transport.Constraint.Compatibility.Supported
