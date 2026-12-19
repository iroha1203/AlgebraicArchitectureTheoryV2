import Formal.SHIGURE.Part5.Transport.CompatibilitySides
import Formal.SHIGURE.Part5.Transport.CompatibilityCut
import Formal.SHIGURE.Part5.Transport.ReductLines

/-!
# 構成14.10c　固定部分の片側の一頂点だけでの sort 交換

## Implementation notes

第8章の記録に使った二つの一次元担体を再利用する。離散部分で第二頂点だけ sort を交換する。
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
/-- 二頂点を選び、辺を固定部分から除く。 -/
abbrev Index := Sides (Discrete Bool)

/-- 二つの sort を持ち、演算を持たない原始表示。 -/
abbrev pres := diagramPresentation two Vertex.point

/-- 固定先の第二頂点でだけラベルを入れ替える。 -/
def flipAt (i : Discrete Bool × Bool) : Bool → Bool :=
  if i.1.as && i.2 then Bool.not else id

/-- 選んだラベル変更は自分自身が逆。 -/
theorem flip_twice (i : Index) (s : Bool) : flipAt i (flipAt i s) = s := by
  unfold flipAt
  split <;> simp

/-- 移動先と移動元の表示を揃える翻訳。 -/
def rename (i j : Index) : Interpretation pres.theory pres.theory where
  onSort s := flipAt j (flipAt i s)
  translation := {
    operation op := by cases op with
      | total f => exact nomatch f
      | quantity q => exact nomatch q
      | partialOp p => exact nomatch p
    relation r := nomatch r
    partialDomain p := nomatch p }
  total f := nomatch f
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves l := nomatch l.val

/-- 演算と関係が空なので sort の一致で導出族を構成できる。 -/
def compare {I H : Interpretation pres.theory pres.theory} (e : I.onSort = H.onSort) :
    ComparisonWitness (P := pres) (Q := pres) I H where
  sorts := e
  operation op := by cases op with
    | total f => exact nomatch f
    | quantity q => exact nomatch q
    | partialOp p => exact nomatch p
  relation r := nomatch r
  partialDomain p := nomatch p

/-- 両側の全経路と同定・逆同定に使う代表。 -/
def family : ChosenInterpretations.{0,0,0,0} Index where
  presentation _ := pres
  rep {i j} _ := rename i j
  unit i := compare (funext (flip_twice i))
  composition {i j l} _ _ := compare (by
    funext s
    exact congrArg (flipAt l) (flip_twice j (flipAt i s)).symm)
  identificationIndex := Empty
  identificationSource e := nomatch e
  identificationTarget e := nomatch e
  identificationLeft e := nomatch e
  identificationRight e := nomatch e
  identification e := nomatch e

/-- 関係を持たない。 -/
instance noRelation (i : Index) : IsEmpty (family.presentation i).signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- 部分演算を持たない。 -/
instance noPartial (i : Index) : IsEmpty (family.presentation i).signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

end Swap
end SHIGURE.Transport.Constraint.Compatibility.Supported
