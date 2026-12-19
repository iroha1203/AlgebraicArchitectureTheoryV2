import Formal.SHIGURE.Part5.Diagnostics.GlobalCriterion
import Formal.SHIGURE.Part5.Diagnostics.CellMapReindex

/-!
# 定理16.25　有限ラベル族から成分への射影

## Implementation notes

命題16.2 の共通ラベル制限を一元集合に適用する。Unit に置換するとラベルが大きい宇宙にある場合に加群の圏が変わるため、元の添字の部分型を使う。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect CategoryTheory.Limits
namespace Area
variable (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)

/-- 定理16.25 の単一成分。支持と値の条件は元の制限。 -/
def single (l : I) : Area K T ({l} : Set I) :=
  ⟨P.support,P.mono,fun j => P.values j.val⟩

/-- 定理16.25 の単一成分の可視系。 -/
theorem single_cells (l : I) (j : ({l} : Set I)) :
    (P.single l).cells j = P.cells j.val := rfl

/-- 定理16.25 の単一成分への複体の射。 -/
def select (l : I) : P.complex k ⟶ (P.single l).complex k :=
  Family.restrictLabels P.cells k {l}

/-- 定理16.25 の比較と単一成分への射影は可換。 -/
theorem map_select (l : I) :
    P.map Q k m ρ hm hs hv ≫ P.select k l =
    Q.select k l ≫ (P.single l).map (Q.single l) k m ρ hm hs (fun j => hv j.val) :=
  Three.hom_ext rfl rfl rfl

/-- 定理16.25 のコホモロジーのラベル射影。 -/
abbrev coord (n : ℤ) (l : I) := (homologyMap (P.select k l) n).hom

/-- 定理16.25 の比較の誘導射も各座標で計算できる。 -/
theorem coord_map (n : ℤ) (l : I) (x : (Q.complex k).homology n) :
    P.coord k n l ((homologyMap (P.map Q k m ρ hm hs hv) n).hom x) =
    (homologyMap ((P.single l).map (Q.single l) k m ρ hm hs (fun j => hv j.val)) n).hom
      (Q.coord k n l x) := by
  have h := congrArg (fun f => homologyMap f n) (P.map_select Q k m ρ hm hs hv l)
  simp only [homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h x

end Area

end SHIGURE.Diagnostic.Gluing
