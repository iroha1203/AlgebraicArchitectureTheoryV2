import Formal.SHIGURE.Part5.Diagnostics.GlueSquare
import Formal.SHIGURE.Part5.Diagnostics.GlueUnit
import Formal.SHIGURE.Part5.Diagnostics.GlueShort

/-!
# 定理16.24　単独の領域選択と Law 成分

## Implementation notes

ラベルを一つに限定するときも、両側で同じ値集合を先に課してから実際の交差を取る。単一成分の複体を unitIso によって定義16.1 のセル複体に戻す。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

namespace Area
variable (P : Area K T I) (Q : Area M U I) (l : I)

/-- 定理16.24・16.25 の一つのラベル条件だけを課す。 -/
def focus : Area K T Unit := ⟨P.support,P.mono,fun _ => P.values l⟩

/-- 定理16.24 の一つのラベルでは領域と値集合に同時に属する点で選ぶ。 -/
theorem focus_cells_part (A : Set T) :
    ((P.focus l).part A).cells () = P.support.visible P.mono (P.values l ∩ A) :=
  P.cells_part A l

/-- 定理16.24 の両領域でラベルを固定してから実セル交差を取る。 -/
theorem focus_cells_meet (A B : Set T) :
    ((P.focus l).meet A B).cells () = (P.meet A B).cells l := rfl

/-- 式(16.24a) のラベル別の短完全性。 -/
theorem focus_short (Λ : Type r) [CommRing Λ] (A B : Set T) :
    ((P.focus l).row Λ A B).ShortExact := (P.focus l).short Λ A B

/-- 定理16.24 のラベル別の比較が実際の可視セルの比較に一致する。 -/
theorem focus_naturality (Λ : Type r) [CommRing Λ] (m : CellMap K M) (ρ : T → U)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ a, Set.MapsTo ρ (P.values a) (Q.values a)) :
    (P.focus l).map (Q.focus l) Λ m ρ hm hs (fun _ => hv l) ≫
        ((P.focus l).unitIso Λ).hom =
      ((Q.focus l).unitIso Λ).hom ≫ Three.map (P.component Q Λ m ρ hm hs hv l) :=
  (P.focus l).unitIso_naturality (Q.focus l) Λ m ρ hm hs (fun _ => hv l)

end Area

variable {S L : Type i} {W : L → Type*} {D : ReadingData S L W}
    (P : Input D K T) (Q : Input D M U) (l : Label D.value)
    (Λ : Type r) [CommRing Λ] (m : CellMap K M) (ρ : T → U)
    (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)

/-- 命題16.2 の実際の Law 値成分と定理16.24 の一成分の比較の同定。 -/
theorem ofInput_component :
    (ofInput P).component (ofInput Q) Λ m ρ hm hs (P.maps_label Q ρ hq) l =
      P.component Q Λ m ρ hq hm hs l := rfl

/-- 定理16.24 の一つの Law 値での短複体の比較。ラベル保存は粗視化から得る。 -/
def lawRowMap (A B : Set U) :
    ((ofInput Q).focus l).row Λ A B ⟶
      ((ofInput P).focus l).row Λ (ρ ⁻¹' A) (ρ ⁻¹' B) :=
  ((ofInput P).focus l).rowMap ((ofInput Q).focus l) Λ m ρ hm hs
    (fun _ => P.maps_label Q ρ hq l) A B

/-- 定理16.24 の成分別比較は全ラベルの場合と同じセル対応を使う。 -/
theorem lawRowMap_eq (A B : Set U) :
    lawRowMap P Q l Λ m ρ hq hm hs A B =
      ((ofInput P).focus l).rowMap ((ofInput Q).focus l) Λ m ρ hm hs
        (fun _ => P.maps_label Q ρ hq l) A B := rfl

end SHIGURE.Diagnostic.Gluing
