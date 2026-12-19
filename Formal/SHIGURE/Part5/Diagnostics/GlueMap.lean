import Formal.SHIGURE.Part5.Diagnostics.GlueArea
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 定理16.24　支持の対応と比較の合成

## Implementation notes

実セル交差からの二つの射影は支持点の選び方が異なる。支持の写像を固定する方法では両者を比較できないので、セル名での一致だけから合成を比較する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

namespace Area
variable {V : Type*} (P : Area K T I) (Q : Area M U I) (R : Area N V I)
    (Λ : Type r) [CommRing Λ] (m : CellMap K M) (ρ : T → U)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l))

/-- 定理16.24 の比較と制限に用いる命題16.2 の成分。 -/
def component (l : I) : (Q.cells l).short Λ ⟶ (P.cells l).short Λ :=
  (m.visibleMap P.mono Q.mono hs (hv l)).shortMap Λ
    (hm.visibleMap P.mono Q.mono hs (hv l))

/-- 定理16.24 の比較と制限。支持とラベル条件を保つ対応を引き戻す。 -/
def map : Q.complex Λ ⟶ P.complex Λ := Family.map (P.component Q Λ m ρ hm hs hv)

/-- 定理16.24 の各ラベルでの成分が全体の比較を決める。 -/
theorem map_eq : P.map Q Λ m ρ hm hs hv = Family.map (P.component Q Λ m ρ hm hs hv) := rfl

/-- 定理16.24 でラベルごとにセル対応を合成し、引き戻しの逆順の合成を得る。 -/
theorem map_comp (n : CellMap M N) (σ : U → V) (hn : n.Compatible)
    (ht : n.MapsSupport σ Q.support R.support)
    (hw : ∀ l, Set.MapsTo σ (Q.values l) (R.values l)) :
    P.map R Λ (m.thenMap n) (σ ∘ ρ) (hm.thenMap hn) (hs.thenMap ht)
      (fun l => (hw l).comp (hv l)) =
        Q.map R Λ n σ hn ht hw ≫ P.map Q Λ m ρ hm hs hv := by
  rw [map_eq, map_eq, map_eq, ← Family.map_comp]
  apply congrArg Family.map
  funext l
  unfold component
  rw [← CellMap.shortMap_thenMap]
  apply Input.shortMap_congr
  exact CellMap.visibleMap_thenMap m n P.mono Q.mono R.mono hs ht (hv l) (hw l)

/-- 定理16.24 の実セル交差では、点の写像が違ってもセル対応が一致すればよい。 -/
theorem map_congr (n : CellMap K M) (σ : T → U) (hn : n.Compatible)
    (ht : n.MapsSupport σ P.support Q.support)
    (hw : ∀ l, Set.MapsTo σ (P.values l) (Q.values l)) (e : m = n) :
    P.map Q Λ m ρ hm hs hv = P.map Q Λ n σ hn ht hw := by
  subst n
  rw [map_eq, map_eq]
  apply congrArg Family.map
  funext l
  unfold component
  apply Input.shortMap_congr
  apply CellMap.ext
  · exact funext fun _ => Subtype.ext rfl
  · funext x
    apply Option.map_injective Subtype.val_injective
    rw [CellMap.visibleMap_e, CellMap.visibleMap_e]
  · funext x
    apply Option.map_injective Subtype.val_injective
    rw [CellMap.visibleMap_f, CellMap.visibleMap_f]

end Area

end SHIGURE.Diagnostic.Gluing
