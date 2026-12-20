import Formal.SHIGURE.Part5.Geometry.BettiLocal
import Formal.SHIGURE.Part5.Geometry.BettiStalkTest
import Formal.SHIGURE.Part5.Geometry.BettiRestrict
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# 補題D.4　局所有界性の正負の例

## Implementation notes

同じスキームで零複体と全次数に構造層を置いた零微分の複体を比較する。
負例では自由代表の選択を固定せず、任意の近傍で上限を超える次数の
コホモロジーが消えないことを使う。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}}
open CategoryTheory.Limits
open scoped ZeroObject

/-- 補題D.4 の零複体。制限の各項で零性を直接使える表示にする。 -/
def emptyComplex (X : Scheme.{u}) : CochainComplex X.Modules ℤ where
  X _ := 0
  d _ _ := 0

/-- 補題D.4 の階数零の自由層には生成元がない。 -/
private theorem standard_zero (X : Scheme.{u}) : IsZero (standard X 0) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin 0))).hom_ext
  intro j
  exact isEmptyElim j.as

/-- 命題D.5 の完全性の肯定例。 -/
theorem perfect_emptyComplex (X : Scheme.{u}) : Perfect (emptyComplex X) := by
  intro x
  let U : X.Opens := ⊤
  let P : CochainComplex U.toScheme.Modules ℤ := onOpen (emptyComplex X) U
  have h (i : ℤ) : IsZero (P.X i) :=
    (Scheme.Modules.restrictFunctor U.ι).map_isZero (isZero_zero _)
  exact ⟨U, trivial, P, 0, 0, (P.isStrictlyGE_iff 0).mpr (fun i _ => h i),
    (P.isStrictlyLE_iff 0).mpr (fun i _ => h i),
    fun i => ⟨0, ⟨(h i).iso (standard_zero _)⟩⟩, ⟨Iso.refl _⟩⟩

/-- 補題D.4 の擬連接性の肯定例。 -/
theorem pseudoCoherent_emptyComplex (X : Scheme.{u}) : PseudoCoherent (emptyComplex X) :=
  (perfect_emptyComplex X).pseudoCoherent

/-- 補題D.4 の上の有界性を調べるために全次数に構造層を置く。 -/
def unbounded (X : Scheme.{u}) : CochainComplex X.Modules ℤ where
  X _ := SheafOfModules.unit X.ringCatSheaf
  d _ _ := 0

/-- 補題D.4 の負例。指定した点を含むどの開集合でも上に有界な代表は存在しない。 -/
theorem not_pseudoCoherent_unbounded (x : X) : ¬ PseudoCoherent (unbounded X) := by
  intro h
  obtain ⟨U, hx, P, b, hb, _, ⟨e⟩⟩ := h x
  letI := HasDerivedCategory.standard U.toScheme.Modules
  let D := onOpen (unbounded X) U
  let i := b + 1
  let j : D.homology i ≅ P.homology i :=
    (DerivedCategory.homologyFunctorFactors _ i).symm.app D ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app P
  have hz := (P.sc i).exact_of_isZero_X₂ (P.isZero_of_isStrictlyLE b i (by unfold i; omega))
  have hd : (D.sc i).Exact := (D.sc i).exact_iff_isZero_homology.mpr
    (((P.sc i).exact_iff_isZero_homology.mp hz).of_iso j)
  have hd' : ∀ i j, D.d i j = 0 := fun _ _ => (Scheme.Modules.restrictFunctor U.ι).map_zero _ _
  have hr : IsZero (D.X i) := hd.isZero_of_both_zeros (hd' _ _) (hd' _ _)
  let y : U.toScheme := ⟨x, hx⟩
  have hs := (moduleStalk y ⋙ ModuleCat.restrictScalars (U.ι.stalkMap y).hom).map_isZero hr
  have ht := hs.of_iso ((restrictStalkIso U.ι y).symm.app (SheafOfModules.unit X.ringCatSheaf))
  exact (unit_test x).2 ((ConcreteCategory.congr_hom
    (ht.eq_of_src ((moduleStalk x).map (𝟙 _)) ((moduleStalk x).map 0)) _).trans (unit_test x).1)

/-- 命題D.5 の完全性の否定例。 -/
theorem not_perfect_unbounded (x : X) : ¬ Perfect (unbounded X) :=
  fun h => not_pseudoCoherent_unbounded x h.pseudoCoherent

end SHIGURE.Diagnostic.Betti
