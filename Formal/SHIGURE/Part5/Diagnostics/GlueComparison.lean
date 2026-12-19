import Formal.SHIGURE.Part5.Diagnostics.GlueMap

/-!
# 定理16.24　各領域と実セル交差への比較の制限

## Implementation notes

式(16.24a) の四つの領域で命題16.2 と同じセル対応を使う。
和集合と各領域では支持を逆像に制限する。実セル交差では二つの支持点が
異なってもよいので、共通の一点を要求する支持の制限を避け、積写像で各点を運ぶ。
両構成を `Area.map` に帰着して、その合成則を制限との可換性に使えるようにする。
ofInput の simps は構成後の支持と値集合を元の入力のものへ簡約する。
この構成には定義16.1 の可換環係数で十分である。
-/

open CategoryTheory

universe u v w i r s t

noncomputable section

namespace SHIGURE.Diagnostic.Gluing

variable {K M : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

namespace Area

variable (P : Area K T I) (Q : Area M U I) (Λ : Type r) [CommRing Λ]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)

/-- 定理16.24 の各領域と和集合の比較。命題16.2 のセル条件と支持整合を使い、
各ラベルの保存は Law 値の場合に `Input.maps_label` から得る。 -/
def partMap : (Q.part A).complex Λ ⟶ (P.part (ρ ⁻¹' A)).complex Λ :=
  (P.part (ρ ⁻¹' A)).map (Q.part A) Λ m ρ hm (hs.restrict (Set.mapsTo_preimage ρ A)) hv

/-- 定理16.24 の `partMap` に合成則を適用するための補題。
命題16.2 の支持整合を `CellMap.MapsSupport.restrict` で逆像に制限する。 -/
theorem partMap_eq :
    P.partMap Q Λ m ρ hm hs hv A =
      (P.part (ρ ⁻¹' A)).map (Q.part A) Λ m ρ hm (hs.restrict (Set.mapsTo_preimage ρ A)) hv :=
  rfl

include hs in
/-- 定理16.24 の `meetMap` の支持整合。命題16.2 の条件 3 を二つの逆像に
それぞれ制限すれば、非退化な像は両方の領域で選ばれる。 -/
theorem mapsSupport_meet :
    m.MapsSupport (Prod.map ρ ρ) (P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).support
      (Q.meet A B).support := by
  have ha := hs.restrict (Set.mapsTo_preimage ρ A)
  have hb := hs.restrict (Set.mapsTo_preimage ρ B)
  exact {
    vertex := fun v => (ha.vertex v).prodMap (hb.vertex v)
    edge := fun e b h => (ha.edge e b h).prodMap (hb.edge e b h)
    face := fun f b h => (ha.face f b h).prodMap (hb.face f b h) }

/-- 定理16.24 の実セル交差の比較。命題16.2 のセル条件を保ち、
支持とラベル条件を保存する写像を二つの点に別々に適用する。 -/
def meetMap : (Q.meet A B).complex Λ ⟶ (P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).complex Λ :=
  (P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).map (Q.meet A B) Λ m (Prod.map ρ ρ) hm
    (P.mapsSupport_meet Q m ρ hs A B) (fun l => (hv l).prodMap (hv l))

/-- 定理16.24 の `meetMap` に合成則を適用するための補題。
命題16.2 の支持整合から `mapsSupport_meet` が積写像の支持整合を与える。 -/
theorem meetMap_eq :
    P.meetMap Q Λ m ρ hm hs hv A B =
      (P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).map (Q.meet A B) Λ m (Prod.map ρ ρ) hm
        (P.mapsSupport_meet Q m ρ hs A B) (fun l => (hv l).prodMap (hv l)) :=
  rfl

end Area

variable {S L : Type s} {W : L → Type t} {D : ReadingData S L W}
    (P : Input D K T) (Q : Input D M U)

/-- 定理16.24 に定義16.1 の入力を使うための構成。支持とその単調性を保ち、
全射の各点で Law 値を読む `labelSet` をラベル条件に取る。 -/
@[simps support values]
def ofInput : Area K T (Label D.value) :=
  ⟨P.support, P.mono, labelSet D.value P.q P.surj⟩

/-- 定理16.24 の `partMap` と命題16.2 の支持制限後の比較の一致。
粗視化と条件 1–3 を仮定し、ラベルの保存を `Input.maps_label` で得る。 -/
theorem ofInput_partMap_eq_comparison (Λ : Type r) [CommRing Λ] (m : CellMap K M)
    (ρ : T → U) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support) (A : Set U) :
    (ofInput P).partMap (ofInput Q) Λ m ρ hm hs (P.maps_label Q ρ hq) A =
      (P.restrict (ρ ⁻¹' A)).comparison (Q.restrict A) Λ m ρ hq hm
        (hs.restrict (Set.mapsTo_preimage ρ A)) :=
  rfl

end SHIGURE.Diagnostic.Gluing
