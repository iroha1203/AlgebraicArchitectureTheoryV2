import Formal.SHIGURE.Part5.Diagnostics.Cells
import Formal.SHIGURE.Part5.Diagnostics.LawRead
import Formal.SHIGURE.Part1.ContextModels

/-!
# 定義16.1　第3章の宣言被覆の交差に基づくセル支持

## Implementation notes

被覆の添字と有限セル系の頂点を全単射で対応させる。辺・面の名前は
セル系のものを使い、同じ宣言交差をもつ出現も別々に扱う。三重交差は
01 と 12 の二つの辺の交差で表し、残る 02 への包含を端点条件から示す。

各 Source の参照集合には Law 入力、読み出しの式、記録した witness の
参照を合わせて入れる。まず各交差上で同一の Source が読めるか調べ、
その後で reading の像を取る。十分性は Law 値についての条件であり、
異なる Source が同じ値を持ちうるため、頂点ごとに像を取ってから交差すると
共通に読める Source のない値が入る場合がある。
-/

noncomputable section
universe u v w x y

namespace SHIGURE.Diagnostic

open CategoryTheory DeclarationContext

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}

/-- 定義16.1 の被覆元と選んだ交差の出現。有限性は頂点との全単射から従う。 -/
structure CoverCells (C : DeclarationCover U) where
  /-- 二重交差・三重交差の名前とその接続をもつ有限セル系。 -/
  cells : Cells.{v}
  /-- 各頂点に対応する被覆元の添字。 -/
  index : cells.V ≃ C.Index

namespace CoverCells

variable {C : DeclarationCover U} (D : CoverCells.{u,v} C)

/-- 定義16.1 の頂点が指定する第3章の閉文脈。 -/
def vertex (i : D.cells.V) : DeclarationContext P := C.piece (D.index i)

include D in
/-- 頂点の添字を通じて被覆の有限性を取り出す。 -/
theorem finite_index : Finite C.Index := Finite.of_equiv D.cells.V D.index

/-- 頂点文脈はすべて元の文脈に含まれる。 -/
theorem vertex_le (i : D.cells.V) : D.vertex i ≤ U := C.subset (D.index i)

/-- 宣言の被覆条件は出現を指定した後も全頂点で成り立つ。 -/
theorem union_vertex : union D.vertex = U := by
  refine le_antisymm (union_le D.vertex_le) ?_
  intro d hd
  obtain ⟨i, hi⟩ := C.covers hd
  obtain ⟨j, rfl⟩ := D.index.surjective i
  exact ⟨j, hi⟩

/-- 定義16.1 の向き付き二重交差。ループでも両端を保持する。 -/
def edge (e : D.cells.E) : DeclarationContext P :=
  inter (D.vertex (D.cells.s e)) (D.vertex (D.cells.t e))

/-- 二重交差から始点への包含。 -/
theorem edge_src (e : D.cells.E) : D.edge e ≤ D.vertex (D.cells.s e) := inter_le_left _ _

/-- 二重交差から終点への包含。 -/
theorem edge_tgt (e : D.cells.E) : D.edge e ≤ D.vertex (D.cells.t e) := inter_le_right _ _

/-- 指定した宣言支持が辺で読める条件を両端で判定する。 -/
theorem le_edge_iff (J : DeclarationContext P) (e : D.cells.E) :
    J ≤ D.edge e ↔ J ≤ D.vertex (D.cells.s e) ∧ J ≤ D.vertex (D.cells.t e) :=
  ⟨fun h => ⟨le_trans h (D.edge_src e), le_trans h (D.edge_tgt e)⟩,
    fun h => le_inter h.1 h.2⟩

/-- 定義16.1 の三重交差。01 の終点と 12 の始点は同じ頂点である。 -/
def face (f : D.cells.F) : DeclarationContext P :=
  inter (D.edge (D.cells.e01 f)) (D.edge (D.cells.e12 f))

/-- 三重交差から最初の辺への包含。 -/
theorem face_first (f : D.cells.F) : D.face f ≤ D.edge (D.cells.e01 f) := inter_le_left _ _

/-- 三重交差から最後の辺への包含。 -/
theorem face_last (f : D.cells.F) : D.face f ≤ D.edge (D.cells.e12 f) := inter_le_right _ _

/-- 三重交差から中央の辺への包含は第零・第二頂点の一致から従う。 -/
theorem face_middle (f : D.cells.F) : D.face f ≤ D.edge (D.cells.e02 f) := by
  rw [le_edge_iff, ← D.cells.v0 f, D.cells.v2 f]
  exact ⟨le_trans (D.face_first f) (D.edge_src _), le_trans (D.face_last f) (D.edge_tgt _)⟩

/-- 三重交差での可読性は三つの頂点で同じ宣言支持が読めることと同値。 -/
theorem le_face_iff (J : DeclarationContext P) (f : D.cells.F) :
    J ≤ D.face f ↔ J ≤ D.vertex (D.cells.s (D.cells.e01 f)) ∧
      J ≤ D.vertex (D.cells.t (D.cells.e01 f)) ∧ J ≤ D.vertex (D.cells.t (D.cells.e12 f)) := by
  constructor
  · intro h
    obtain ⟨h₀, h₁⟩ := (D.le_edge_iff J _).mp (le_trans h (D.face_first f))
    exact ⟨h₀, h₁, le_trans (le_trans h (D.face_last f)) (D.edge_tgt _)⟩
  · rintro ⟨h₀, h₁, h₂⟩
    refine le_inter ((D.le_edge_iff J _).mpr ⟨h₀, h₁⟩) ((D.le_edge_iff J _).mpr ⟨?_, h₂⟩)
    rw [← D.cells.v1 f]
    exact h₁

/-- 定義16.1 の両端から同一の二重交差への制限はモデルとその射で一致する。 -/
theorem edge_res (e : D.cells.E) :
    res (D.vertex_le (D.cells.s e)) ⋙ res (D.edge_src e) =
      res (D.vertex_le (D.cells.t e)) ⋙ res (D.edge_tgt e) :=
  (res_comp _ _).trans (res_comp _ _).symm

/-- 辺文脈から元の文脈への包含。三辺からの制限に用いる。 -/
theorem edge_le (e : D.cells.E) : D.edge e ≤ U := le_trans (D.edge_src e) (D.vertex_le _)

/-- 定義16.1 の三辺を経る三重交差への制限は第3章の関手として一致する。 -/
theorem face_res (f : D.cells.F) :
    (res (D.edge_le (D.cells.e01 f)) ⋙ res (D.face_first f) =
      res (D.edge_le (D.cells.e02 f)) ⋙ res (D.face_middle f)) ∧
    (res (D.edge_le (D.cells.e02 f)) ⋙ res (D.face_middle f) =
      res (D.edge_le (D.cells.e12 f)) ⋙ res (D.face_last f)) :=
  ⟨(res_comp _ _).trans (res_comp _ _).symm, (res_comp _ _).trans (res_comp _ _).symm⟩

variable {S : Type w} {T : Type x} (refs : S → Set (Declaration P)) (q : S → T)

/-- 定義16.1 で閉文脈 V の上で一つの Source の全参照を読める値の集合。 -/
def readings (V : DeclarationContext P) : Set T :=
  q '' {s | closure (refs s) ≤ V}

/-- 第3章の依存閉包を取る前の参照だけで可読性を判定できる。 -/
theorem mem_readings_iff (V : DeclarationContext P) (t : T) :
    t ∈ readings refs q V ↔ ∃ s, refs s ⊆ V.declarations ∧ q s = t := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, closure_le_iff.mp hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, closure_le_iff.mpr hs, rfl⟩

/-- 定義16.1 の支持に属する値には、すべての参照を同時に保持する Source がある。
その参照だけを使う式は、第3章の制限後にも同じ入力で同じ真偽を持つ。
Law の前件・結論に加え、読み出す項の値グラフや指定した witness での本体にも適用できる。 -/
theorem restrict_readings {V : DeclarationContext P} {t : T} (ht : t ∈ readings refs q V)
    (A : Structure P.signature) :
    ∃ (s : S) (hs : refs s ⊆ V.declarations), q s = t ∧
      ∀ {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
        (hp : Declaration.formulaSupport p ⊆ refs s) (args : Assignment A.carrier Γ),
        (RestrictedEvaluation.restrict V A).holds p (hp.trans hs) args ↔ p.Holds A args := by
  obtain ⟨s, hs, rfl⟩ := (mem_readings_iff refs q V t).mp ht
  exact ⟨s, hs, rfl, fun p hp args => RestrictedEvaluation.restrict_holds_iff V A p (hp.trans hs) args⟩

/-- より広い文脈へは同じ Source を使って値を送れる。 -/
theorem readings_mono : Monotone (readings refs q) := by
  rintro V V' h _ ⟨s, hs, rfl⟩
  exact ⟨s, le_trans hs h, rfl⟩

/-- 定義16.1 の頂点・辺・面の各交差で全参照を保つ一般支持。 -/
def support : Support D.cells T where
  v i := readings refs q (D.vertex i)
  e e := readings refs q (D.edge e)
  f f := readings refs q (D.face f)

/-- 頂点の支持は対応する被覆元で読める値からなる。 -/
theorem support_vertex (i : D.cells.V) :
    (D.support refs q).v i = readings refs q (C.piece (D.index i)) := rfl

/-- 二重交差では両端で同じ Source が読めることを要求する。 -/
theorem mem_support_edge_iff (e : D.cells.E) (t : T) :
    t ∈ (D.support refs q).e e ↔ ∃ s, q s = t ∧
      closure (refs s) ≤ D.vertex (D.cells.s e) ∧ closure (refs s) ≤ D.vertex (D.cells.t e) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, rfl, (D.le_edge_iff _ e).mp hs⟩
  · rintro ⟨s, rfl, hs⟩
    exact ⟨s, (D.le_edge_iff _ e).mpr hs, rfl⟩

/-- 三重交差では同じ Source が三辺のすべてで読める。 -/
theorem mem_support_face_iff (f : D.cells.F) (t : T) :
    t ∈ (D.support refs q).f f ↔ ∃ s, q s = t ∧
      closure (refs s) ≤ D.edge (D.cells.e01 f) ∧ closure (refs s) ≤ D.edge (D.cells.e02 f) ∧
      closure (refs s) ≤ D.edge (D.cells.e12 f) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, rfl, le_trans hs (D.face_first f), le_trans hs (D.face_middle f),
      le_trans hs (D.face_last f)⟩
  · rintro ⟨s, rfl, h, _, k⟩
    exact ⟨s, le_inter h k, rfl⟩

/-- 定義16.1 の五つの支持包含は宣言交差の包含から従う。 -/
theorem support_mono : (D.support refs q).FaceMono :=
  ⟨fun e => readings_mono refs q (D.edge_src e), fun e => readings_mono refs q (D.edge_tgt e),
    fun f => readings_mono refs q (D.face_first f), fun f => readings_mono refs q (D.face_middle f),
    fun f => readings_mono refs q (D.face_last f)⟩

/-- 十分な全射を通じた定義16.1 のラベル可視性を各交差の Source に戻す。 -/
theorem visible_iff {L : Type w} {W : L → Type y} (value : ∀ l, S → W l)
    (hq : Function.Surjective q) (h : Sufficient value q) (a : Label value)
    (V : DeclarationContext P) :
    (∃ t ∈ readings refs q V, descend value q hq a.1 t = a.2.val) ↔
      ∃ s, refs s ⊆ V.declarations ∧ value a.1 s = a.2.val := by
  constructor
  · rintro ⟨t, ht, ha⟩
    obtain ⟨s, hs, rfl⟩ := (mem_readings_iff refs q V t).mp ht
    exact ⟨s, hs, (descend_apply value q hq h a.1 s).symm.trans ha⟩
  · rintro ⟨s, hs, ha⟩
    exact ⟨q s, (mem_readings_iff refs q V _).mpr ⟨s, hs, rfl⟩,
      (descend_apply value q hq h a.1 s).trans ha⟩

end CoverCells
end SHIGURE.Diagnostic
