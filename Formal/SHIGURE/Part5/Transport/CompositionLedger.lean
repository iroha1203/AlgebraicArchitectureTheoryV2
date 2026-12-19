import Formal.SHIGURE.Part5.Transport.CompositionWitness
import Formal.SHIGURE.Part5.Transport.CompositionExecution
import Formal.SHIGURE.Part5.Transport.LedgerWords
import Formal.SHIGURE.Part5.Transport.SolutionRuleTest

/-!
# 定理14.10　台帳の変更に二通りの証人を付ける例

## Implementation notes

例14.8 の内部表示の変更を、証人のビットを反転する読み取りで運ぶ。
各段階の評価値はそのビットそのもので、両方とも許容する。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.SemanticChanges.Ledger
    SHIGURE.ConstrainedChanges SHIGURE.Transport.Account SHIGURE.Transport.Solution
    SHIGURE.Transport.Solution.BitRules
noncomputable section
namespace SHIGURE.Transport.Composition.LedgerTest

/-- 例14.8 で係数を整数に取った分割台帳。 -/
def ledger : Machine where
  sort := SplitSort ℤ
  system := split ℤ 1 (-1)

/-- 例14.8 の翻訳と状態写像を同時に保持する意味射。 -/
def compact : ledger ⟶ ledger :=
  (⟨collectTranslation ℤ,collectMap ℤ,collect_forward ℤ⟩ : Machine.Simulation ledger ledger)

/-- 許容された二つの記録の意味射は共通。 -/
def display : AdmissibleGroupoid data (rules id).Q ⥤ ChangeGroupoid Machine :=
  (Functor.const _).obj (change _ compact)

/-- 各段階でビットを反転しても意味射は同じ。 -/
def square : (reading Bool.not).admitted ⋙ display ≅ display ⋙ mapChanges (𝟭 _) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (mapChanges (𝟭 Machine.{0})).map (𝟙 (change _ compact))
    rw [CategoryTheory.Functor.map_id])

/-- 記録のビットを公開する。 -/
def value : Solution.Formula (RecordEndpointFiber display .source ⟨ledger⟩) Bool :=
  .leaf { obj := fun x => x.fst.obj
          map := fun f => f.fst.hom }

/-- 読み取りでの値の変化。 -/
theorem flips : Formula.Respects
    ((reading Bool.not).marked (𝟭 _) square .source ⟨ledger⟩) value value Bool.not :=
  .leaf fun _ => rfl

/-- 一段階の条件付き解。 -/
def stage (b : Bool) : Fiber value Set.univ :=
  conditionalFiberObj _ _ value.evaluation Set.univ
    (show AdmissibleGroupoid data (rules id).Q from ⟨Discrete.mk b,Set.mem_univ (Discrete.mk b)⟩)
    (Iso.refl _) ⟨b,Set.mem_univ b⟩ rfl

/-- 異なるビットの解を順に貼る。 -/
def pair : Pair (stageArrow value Set.univ) :=
  ⟨stage false,stage true,Iso.refl _⟩

/-- 定理14.10 の合成比較を与える原始データ由来の一段の比較。 -/
abbrev endpointIso := stageIso (reading Bool.not) (𝟭 _) square .source ⟨ledger⟩ flips
  (V := Set.univ) (V' := Set.univ) (fun {_} _ => Set.mem_univ _)

end SHIGURE.Transport.Composition.LedgerTest
