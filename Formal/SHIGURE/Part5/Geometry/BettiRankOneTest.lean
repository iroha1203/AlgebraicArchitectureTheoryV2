import Formal.SHIGURE.Part5.Geometry.BettiUpper
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections

/-!
# 補題D.4　次数 1 の構造層の導来ファイバー

## Implementation notes

任意のスキームで次数 1 に構造層を置く。開集合への制限そのものを局所代表とし、
導来ファイバーの次元を三項の式で検査する。両端の基底の添字が空なので、
微分の具体的な成分を計算せずに行列の零性が従う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}}

/-- 補題D.4 の非零の肯定例に使う複体。次数 1 にのみ構造層を置く。 -/
def lineComplex (X : Scheme.{u}) : CochainComplex X.Modules ℤ where
  X i := if i = 1 then SheafOfModules.unit X.ringCatSheaf else 0
  d _ _ := 0

/-- 補題D.4 の例で、次数 1 の項はどの開集合でも階数 1 の自由層。 -/
private def lineBasis (U : X.Opens) :
    (onOpen (lineComplex X) U).X 1 ≅ standard U.toScheme 1 := by
  let M := SheafOfModules.unit X.ringCatSheaf
  let e : M ≅ standard X 1 := (coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => M)).symm
  change (Scheme.Modules.restrictFunctor U.ι).obj (if (1 : ℤ) = 1 then M else 0) ≅ _
  rw [if_pos rfl]
  exact (Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (standard X 1) ≪≫
    SchemeDescent.freeModuleSheafPullbackIso U.ι 1

/-- 補題D.4 の例の他次数の制限は零。 -/
private theorem line_zero (U : X.Opens) (i : ℤ) (hi : i ≠ 1) :
    IsZero ((onOpen (lineComplex X) U).X i) := by
  apply (Scheme.Modules.restrictFunctor U.ι).map_isZero
  change IsZero (if i = 1 then SheafOfModules.unit X.ringCatSheaf else 0)
  rw [if_neg hi]
  exact isZero_zero _

/-- 補題D.4 の例で零項に空の基底を選ぶ。 -/
private def emptyBasis (U : X.Opens) (i : ℤ) (hi : i ≠ 1) :
    (onOpen (lineComplex X) U).X i ≅ standard U.toScheme 0 :=
  (line_zero U i hi).iso (by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (SheafOfModules.isColimitFreeCofan (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 0))).hom_ext
    intro j
    exact isEmptyElim j.as)

/-- 補題D.4 の例の各項の有限自由性。 -/
private theorem line_free (U : X.Opens) (i : ℤ) :
    ∃ n, Nonempty ((onOpen (lineComplex X) U).X i ≅ standard U.toScheme n) := by
  by_cases e : i = 1
  · subst i
    exact ⟨1, ⟨lineBasis U⟩⟩
  · exact ⟨0, ⟨emptyBasis U i e⟩⟩

/-- 命題D.5 の完全複体の例。両側の上限・下限は 1。 -/
theorem perfect_lineComplex (X : Scheme.{u}) : Perfect (lineComplex X) := by
  intro x
  let U : X.Opens := ⊤
  let P : CochainComplex U.toScheme.Modules ℤ := onOpen (lineComplex X) U
  exact ⟨U, trivial, P, 1, 1, (P.isStrictlyGE_iff 1).mpr (fun i hi => line_zero U i (by omega)),
    (P.isStrictlyLE_iff 1).mpr (fun i hi => line_zero U i (by omega)), line_free U, ⟨Iso.refl _⟩⟩

/-- 補題D.4 の次数 1 の構造層。完全性から導来ファイバーの一次次元を各点で検査する。 -/
theorem line_test (X : Scheme.{u}) :
    let h := (perfect_lineComplex X).pseudoCoherent
    (∀ x, betti h x = 1) ∧ UpperSemicontinuous (betti h) := by
  intro h
  refine ⟨fun x => ?_, upperSemicontinuous_betti h⟩
  let U : X.Opens := ⊤
  let P : CochainComplex U.toScheme.Modules ℤ := onOpen (lineComplex X) U
  letI := HasDerivedCategory.standard U.toScheme.Modules
  refine (betti_onOpen h U P 1 ((P.isStrictlyLE_iff 1).mpr (fun i hi => line_zero U i (by omega)))
    (line_free U) (Iso.refl _) (emptyBasis U 0 (by decide)) (lineBasis U)
    (emptyBasis U 2 (by decide)) ⟨x, trivial⟩).trans ?_
  generalize sectionMatrix _ _ _ = A
  generalize sectionMatrix _ _ _ = B
  rw [value, map_block, rank_block, Subsingleton.elim (A.map _) 0,
    Subsingleton.elim (B.map _) 0, Matrix.rank_zero, Matrix.rank_zero, Fintype.card_fin]

end SHIGURE.Diagnostic.Betti
