import Formal.SHIGURE.Part5.Transport.CompatibilityValueInputs

/-!
# 構成14.10c　制限先の原始式の引き戻し

## Implementation notes

第8章の保持座標の全単射と部分集合の包含を合成し、変数名を元に戻す。
この作用と宣言制限の往復を多項式環で証明する。係数環上の関数だけを比較すると
有限体などで異なる原始式を区別できないためである。
-/

open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility

open Restriction MvPolynomial

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {D : Input k} {n : ℕ}

/-- 構成14.10c の変数名を戻す補題。各表示で第8章の代入は保持変数の改名になる。 -/
private theorem rename_selected (A : Selection P) (p : MvPolynomial P.Coordinate k)
    (h : (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P A.names) :
    let e := selectedCoordinateEquiv P A.names A.trees A.closed
    rename (fun j => (e.symm j).val)
      (selectedDiagramPolynomial P A.names A.trees A.closed p h) = p := by
  let e := selectedCoordinateEquiv P A.names A.trees A.closed
  let f := fun j => (e.symm j).val
  let r := retainedPolynomial (retainedDiagramCoordinates P A.names) p h
  have he : selectedDiagramCoordinateRead P A.names A.trees A.closed =
      (X (R := k) ∘ e) := funext (selectedCoordinate_X P A.names A.trees A.closed)
  have hf : f ∘ e = Subtype.val := funext fun i => congrArg Subtype.val (e.symm_apply_apply i)
  change rename f (bind₁ (selectedDiagramCoordinateRead P A.names A.trees A.closed) r) = p
  rw [he]
  change rename f (rename e r) = p
  rw [rename_rename, hf]
  exact rename_retainedPolynomial _ p h

variable (C : Plan D)

/-- 設定14.9(3) の原始式を制限先から元の記録の座標に移す。 -/
def pullInputs (q : Inputs (smaller C) n) : Inputs D n := fun i j =>
  let A := C.atIndex i
  let e := selectedCoordinateEquiv (D.spec i) A.names A.trees A.closed
  rename (fun t => (e.symm t).val) (q i j)

/-- 構成14.10c の支持の生成。引き戻した原始式は保持宣言だけを使う。 -/
theorem pullInputs_support (q : Inputs (smaller C) n) (i : D.Index) (j : Fin n) :
    (↑(pullInputs C q i j).vars : Set (D.spec i).Coordinate) ⊆
      retainedDiagramCoordinates (D.spec i) (C.atIndex i).names := by
  let A := C.atIndex i
  let e := selectedCoordinateEquiv (D.spec i) A.names A.trees A.closed
  intro c hc
  obtain ⟨t, _, rfl⟩ := mem_vars_rename (fun t => (e.symm t).val) (q i j) hc
  exact (e.symm t).property

/-- 設定14.9(4) の制限は保持された原始式をすべて復元できる。 -/
theorem pullInputs_selected (q : Inputs D n)
    (h : ∀ i j, (↑(q i j).vars : Set (D.spec i).Coordinate) ⊆
      retainedDiagramCoordinates (D.spec i) (C.atIndex i).names) :
    pullInputs C (selectedInputs C q h) = q :=
  funext fun i => funext fun j => rename_selected (C.atIndex i) (q i j) (h i j)

/-- 構成14.10c の引き戻しは各翻訳で変数の単射による改名なので単射である。 -/
theorem pullInputs_injective : Function.Injective (pullInputs (n := n) C) := by
  intro q r h
  funext i j
  let A := C.atIndex i
  let e := selectedCoordinateEquiv (D.spec i) A.names A.trees A.closed
  exact rename_injective (fun t => (e.symm t).val)
    (Subtype.val_injective.comp e.symm.injective) (congrFun (congrFun h i) j)

/-- 設定14.9(4) の制限先で指定した原始式は、引き戻して制限すると同じ式になる。 -/
theorem selectedInputs_pull (q : Inputs (smaller C) n) :
    selectedInputs C (pullInputs C q) (pullInputs_support C q) = q :=
  pullInputs_injective C (pullInputs_selected C _ _)

end SHIGURE.Transport.Constraint.Compatibility
