import Formal.SHIGURE.Part5.Transport.RestrictionData
import Formal.SHIGURE.Part5.Transport.RestrictionCoefficient

/-!
# 構成14.10c　宣言の制限と証人の積

## Implementation notes

各葉で変わる型の添字とその型での値を同時に移す。葉が組立後の出力である場合も含む。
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
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {A B : RuleShape.{u}} (t : A.TypeName → B.TypeName)

/-- 各葉に現れる型の添字を置き換える。 -/
def retype : Witness A → Witness B
  | .empty => .empty
  | .atom i => .atom (t i)
  | .pair x y => .pair (retype x) (retype y)

variable {X Y : RuleData.{u,u} A} {X' Y' : RuleData.{u,u} B}

/-- 型ごとの関数族を証人の組に拡張する。 -/
def onWitness (f : ∀ i, X.Data i → X'.Data (t i)) :
    (w : Witness A) → w.Value X → (retype t w).Value X'
  | .empty,_ => PUnit.unit
  | .atom i,x => f i x
  | .pair a b,x => (onWitness f a x.1,onWitness f b x.2)

/-- 葉ごとに可換なら組の写像も可換。 -/
theorem onWitness_square (f : ∀ i, X.Data i → X'.Data (t i))
    (g : ∀ i, Y.Data i → Y'.Data (t i)) (a : RuleMap X Y) (b : RuleMap X' Y')
    (h : ∀ i x, g i (a.onData i x) = b.onData (t i) (f i x))
    (w : Witness A) (x : w.Value X) :
    onWitness t g w (w.map a x) = (retype t w).map b (onWitness t f w x) := by
  induction w with
  | empty => rfl
  | atom i => exact h i x
  | pair p q hp hq =>
    obtain ⟨u,v⟩ := x
    simp only [Witness.map_pair, retype, onWitness, hp, hq]

variable {D : Input k} (C : Plan D)

/-- 許容記録の証人を宣言制限してから係数を変えてもよい。 -/
theorem select_witness (b : R →ₐ[k] S) (w : Witness (indexedDiagramRuleShape D.spec))
    (x : w.Value (data D R)) :
    onWitness (X := data D S) (X' := data (smaller C) S) (typeSelect C) (dataSelect C)
      w (w.map (change D b) x) =
    (retype (B := indexedDiagramRuleShape (smaller C).spec) (typeSelect C) w).map (change (smaller C) b)
      (onWitness (X := data D R) (X' := data (smaller C) R) (typeSelect C) (dataSelect C) w x) :=
  onWitness_square _ _ _ _ _ (data_square C b) w x

/-- 未検査の記録を葉に含む場合の宣言制限と係数変更。 -/
theorem select_rawWitness (b : R →ₐ[k] S) (w : Witness (indexedDiagramRuleShape D.spec))
    (x : w.Value (rawData D R)) :
    onWitness (X := rawData D S) (X' := rawData (smaller C) S) (typeSelect C) (rawDataSelect C)
      w (w.map (rawChange D b) x) =
    (retype (B := indexedDiagramRuleShape (smaller C).spec) (typeSelect C) w).map (rawChange (smaller C) b)
      (onWitness (X := rawData D R) (X' := rawData (smaller C) R) (typeSelect C) (rawDataSelect C) w x) :=
  onWitness_square _ _ _ _ _ (rawData_square C b) w x

end Restriction
end SHIGURE.Transport.Constraint
