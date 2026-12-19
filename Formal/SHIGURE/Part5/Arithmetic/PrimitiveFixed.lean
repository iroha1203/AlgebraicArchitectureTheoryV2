import Formal.SHIGURE.Part5.Arithmetic.PrimitiveMap

/-!
# 定理16.29　固定セルと禁止辺で零を保つ比較

## Implementation notes

式 (11.4) の部分群に `atEnds` を制限して、微分や指定欠陥との比較に元のセル名を残す。
塔全体の写像を入力とする構成11.20 の比較に限定すると、定理16.29 の任意の核の
整数写像を扱えない。正次数で零を保つことには整数写像の加法性だけを使う。
-/

open CategoryTheory
universe u v w t i j m n s r w' t' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
open Piece

variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x) (L : Layout K) (S : Set L.Candidate)

/-- 定理16.29 の `atEnds` 用補題。構成11.2 の固定部分での零条件を各次数で運ぶ。 -/
theorem atEnds_mem_ker_cut {I : Type*} (t : I → V) (U : Set I) {c : ∀ i, R.A (t i)}
    (hc : c ∈ (cut (fun i => R.A (t i)) U).ker) :
    atEnds φ t c ∈ (cut (fun i => R'.A (t i)) U).ker := by
  rw [AddMonoidHom.mem_ker] at hc ⊢
  change atEnds φ (fun i : U => t i.val) (cut (fun i => R.A (t i)) U c) = 0
  rw [hc, map_zero]

/-- 定理16.29 の次数1の比較。式 (11.4) の固定辺と許可範囲外の候補で零を保つ。 -/
def sendOne : L.C1 R S →+ L.C1 R' S :=
  ((atEnds φ (fun e : Edge V => e.2.1)).comp (L.C1 R S).subtype).codRestrict _ fun a => by
    refine ⟨atEnds_mem_ker_cut φ (fun e : Edge V => e.2.1) L.P.edges a.property.1, ?_⟩
    intro e he
    change φ e.val.2.1 (a.val e.val) = 0
    rw [a.property.2 e he, map_zero]

/-- 定理16.29 の `sendOne` の値。式 (11.4) の許可補正を全辺の経路和へ渡す。 -/
theorem sendOne_val (a : L.C1 R S) :
    (sendOne φ L S a).val = atEnds φ (fun e : Edge V => e.2.1) a.val := rfl

/-- 定理16.29 の次数2の比較。構成11.2 の固定面での零条件を保存する。 -/
def sendTwo : L.C2 R →+ L.C2 R' :=
  ((atEnds φ K.tgt).comp (L.C2 R).subtype).codRestrict _ fun a =>
    atEnds_mem_ker_cut φ K.tgt L.P.faces a.property

/-- 定理16.29 の `sendTwo` の値。構成11.2 の相対欠陥も同じ面の終点で評価できる。 -/
theorem sendTwo_val (a : L.C2 R) :
    (sendTwo φ L a).val = atEnds φ K.tgt a.val := rfl

/-- 定理16.29 の次数3の比較。構成11.2 の固定3セルでの零条件を保存する。 -/
def sendThree : L.C3 R →+ L.C3 R' :=
  ((atEnds φ K.finish).comp (L.C3 R).subtype).codRestrict _ fun a =>
    atEnds_mem_ker_cut φ K.finish L.P.triples a.property

/-- 定理16.29 の `sendThree` の値。構成11.2 の相対群から全3セル上の比較に戻す。 -/
theorem sendThree_val (a : L.C3 R) :
    (sendThree φ L a).val = atEnds φ K.finish a.val := rfl

end SHIGURE.Ariadne.Integral
