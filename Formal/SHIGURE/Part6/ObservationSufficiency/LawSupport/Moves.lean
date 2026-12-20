import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Blocks
import Formal.SHIGURE.Part5.Diagnostics.DeformLaw

/-!
# 定理20.13 の帰結　定理16.22 の基本変形の安全性

## Implementation notes

基本変形の対応には複数辺の和を取る写像もある。命題16.2 の一辺を高々一辺へ送る
対応に限定せず、定理16.22 で構成された鎖写像の双対を各成分に使う。
成分のホモトピー同値から Law 値診断全体の一次同型を得る。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic Diagnostic.Deformation HomologicalComplex
universe u v w r s t j i
noncomputable section

variable {K M : Cells.{u}} {k : Type r} [Field k]

/-- 定理16.22 の鎖写像の双対を三項の形で取り出す。 -/
def shortPull (g : Chain K M k) : M.short k ⟶ K.short k where
  τ₁ := g.pull.f 0
  τ₂ := g.pull.f 1
  τ₃ := g.pull.f 2
  comm₁₂ := ModuleCat.hom_ext g.pull_comm₁
  comm₂₃ := ModuleCat.hom_ext g.pull_comm₂

/-- 三項の成分を整数次数に移すと定理16.22 のコチェイン写像に戻る。 -/
theorem shortPull_map (g : Chain K M k) : Three.map (shortPull g) = g.pull := rfl

/-- 定理16.22 の各成分の往復が与えられたとき、生成された Law 族の比較は一次で同型。 -/
theorem both_isIso {I : Type i} {K M : I → Cells.{u}} (d : ∀ a, Both (K a) (M a) k) :
    IsIso (homologyMap (Family.map (fun a => shortPull (d a).hom)) 1) := by
  apply (blocks_isIso_iff _).mpr
  intro a
  exact inferInstanceAs (IsIso ((d a).pullEquiv.toHomologyIso 1).inv)

variable {S L : Type s} {T : Type v} {W : L → Type t} {D : ReadingData.{s,t,j} S L W}
  (P : Input D K T) {U : Support M T} (d : Basic.{u,v,w} P.support U)

/-- 定理16.22 の基本変形後に同じ reading と Law 族を載せた定義16.1 の入力。 -/
def moved : Input D M T where
  sources := P.sources
  labels := P.labels
  q := P.q
  surj := P.surj
  sufficient := P.sufficient
  support := U
  mono := d.mono P.mono

/-- 定理20.13 の帰結で検査する比較。各ラベルで基本変形を可視範囲へ制限する。 -/
def moveMap (k : Type r) [Field k] : (moved P d).complex k ⟶ P.complex k :=
  Family.map fun a => shortPull (d.both k P.mono (labelSet D.value P.q P.surj a)).hom

/-- 定理20.13 の帰結。定理16.22 の基本変形は任意の十分 Law 族で一次比較の同型を与える。 -/
theorem move_safe (k : Type r) [Field k] : IsIso (homologyMap (moveMap P d k) 1) :=
  both_isIso (K := P.visible) (M := (moved P d).visible)
    (fun a => d.both k P.mono (labelSet D.value P.q P.surj a))

/-- 定理16.22 の細分と逆向きを含む有限合成でも、発生ラベル全体の一次比較は同型。 -/
theorem route_safe {p q : Stage.{u,v,s,t,j} D} (d : Route.{u,v,w,s,t,j} p q)
    (k : Type r) [Field k] :
    IsIso (homologyMap (Family.map fun a => shortPull (d.lawBoth k a).hom) 1) :=
  both_isIso (fun a => d.lawBoth k a)

end
end SHIGURE.LawSupport
