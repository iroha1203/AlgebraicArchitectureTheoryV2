import Formal.SHIGURE.Part5.Diagnostics.CoverCells
import Formal.SHIGURE.Part5.Diagnostics.CellExample

/-!
# 定義16.1　第3章の二つの原始操作の被覆と支持

## Implementation notes

第3章で逆の Law を除いた文脈上のモデルを使う。二つの操作を入力 true で
読むと出力は共に false になる。出力だけを残す全射は十分だが、どちらの
操作を使ったかは記録しない。宣言交差で読める操作の有無と、頂点の値集合を
交差させた結果を同じラベルで比較する。

辺名と面名には二つの Bool を使う。第一成分が終点、第二成分が同一交差の
出現を区別する。各面は最初にループを通り、残る二辺に同じ辺を指定する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.CoverExample

open SHIGURE.Chapter3.OmittedLaw DeclarationContext

/-- 定義16.1 の平行辺、ループ、三角形の辺の重複出現を一緒に持つ有限セル系。 -/
def cells : Cells where
  V := Bool
  E := Bool × Bool
  F := Bool × Bool
  s _ := false
  t e := e.1
  e01 f := (false, f.2)
  e02 f := f
  e12 f := f
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

/-- 第3章の実際の二被覆に交差の出現を割り当てる。 -/
def diagram : CoverCells primitiveCover := ⟨cells, Equiv.refl Bool⟩

/-- 同じ二重交差をもつ二辺は区別され、同じ面内の 02 と 12 は同じ辺を参照する。 -/
theorem occurrences (b : Bool) :
    (show diagram.cells.E from (b, false)) ≠ (b, true) ∧
    diagram.edge (b, false) = diagram.edge (b, true) ∧
    diagram.cells.e02 (b, false) = diagram.cells.e12 (b, false) ∧
    diagram.face (b, false) = diagram.face (b, true) :=
  ⟨fun h => Bool.false_ne_true (congrArg Prod.snd h), rfl, rfl, rfl⟩

/-- 定義16.1 の Source は操作の選択。各操作について指定入力での値を読む。 -/
def data : ReadingData Bool Unit (fun _ => Bool) where
  Expr _ := Assignment constants.carrier ([()] : List Unit)
  expr _ := Assignment.cons true Assignment.empty
  eval _ args b := constants.total b args

/-- 両操作は指定した入力に対してともに false を返す。 -/
theorem value_eq (b : Bool) : data.value () b = false := constants_total b (data.expr ())

/-- 読み出した唯一の値を一点で表す。 -/
def q (_ : Bool) : Unit := ()

/-- 定義16.1 の全射性。 -/
theorem surjective : Function.Surjective q := fun _ => ⟨false, rfl⟩

/-- 同じ値を返すため、操作の選択を忘れた reading でも十分性を満たす。 -/
theorem sufficient : Sufficient data.value q := by
  rintro ⟨⟩ b c _
  exact (value_eq b).trans (value_eq c).symm

/-- 両 Source に共通する実現値のラベル。 -/
def label : Label data.value := ⟨(), false, false, value_eq false⟩

/-- 指定入力と操作の出力に対し、ラベルの値は降下後にも保持される。 -/
theorem label_eq : descend data.value q surjective label.1 () = label.2.val :=
  (descend_apply data.value q surjective sufficient () false).trans (value_eq false)

/-- 第3章の局所モデルの入力と出力を元の Bool で読むための担体の同定。 -/
def decode (b : Bool) : (localModel b).obj.carrier () → Bool :=
  selectedMap whole constants.carrier () (Set.mem_univ _) ∘
    selectedMap (piece b) (ContextStructure.ofStructure whole constants).carrier () (Or.inl rfl)

/-- 第3章の sort の保持により、全ての Bool 入力と出力が局所モデルに残る。 -/
theorem decode_bijective (b : Bool) : Function.Bijective (decode b) :=
  (selectedMap_bijective (U := whole) constants.carrier () (Set.mem_univ _)).comp
    (selectedMap_bijective (U := piece b) (ContextStructure.ofStructure whole constants).carrier ()
      (Or.inl rfl))

/-- 定義16.1 の指定入力と読み出しが、実際に第3章のモデルの頂点制限の
原始操作グラフに属することを確かめる。 -/
theorem vertex_read (b : Bool) :
    primitiveModel.restrict (diagram.vertex_le b) = localModel b ∧
    ∃ x y : (localModel b).obj.carrier (), decode b x = true ∧ decode b y = data.value () b ∧
      (localModel b).obj.evaluation.graph (.total b) (Or.inr rfl)
        (Assignment.cons x Assignment.empty) y := by
  obtain ⟨x, hx⟩ := (decode_bijective b).surjective true
  obtain ⟨y, hy⟩ := (decode_bijective b).surjective (data.value () b)
  exact ⟨primitiveModel_restrict b, x, y, hx, hy,
    (constants.graph_total_iff b (data.expr ()) (decode b y)).mpr hy.symm⟩

/-- 各二重交差の両側からの制限は元のモデルの直接の制限と一致する。 -/
theorem edge_restrict (e : Bool × Bool) :
    (localModel false).restrict (diagram.edge_src e) = primitiveModel.restrict (diagram.edge_le e) ∧
    (localModel e.1).restrict (diagram.edge_tgt e) = primitiveModel.restrict (diagram.edge_le e) := by
  rw [← primitiveModel_restrict false, ← primitiveModel_restrict e.1]
  exact ⟨primitiveModel.restrict_comp _ _, primitiveModel.restrict_comp _ _⟩

/-- 三重交差においても元のモデルから三辺のいずれを経た制限も一致する。 -/
theorem face_restrict (f : Bool × Bool) :
    (primitiveModel.restrict (diagram.edge_le (cells.e01 f))).restrict (diagram.face_first f) =
      (primitiveModel.restrict (diagram.edge_le (cells.e02 f))).restrict (diagram.face_middle f) ∧
    (primitiveModel.restrict (diagram.edge_le (cells.e02 f))).restrict (diagram.face_middle f) =
      (primitiveModel.restrict (diagram.edge_le (cells.e12 f))).restrict (diagram.face_last f) :=
  ⟨congrArg (fun F => CategoryTheory.Functor.obj F primitiveModel) (diagram.face_res f).1,
    congrArg (fun F => CategoryTheory.Functor.obj F primitiveModel) (diagram.face_res f).2⟩

/-- 各 Source は共有 sort と指定した単項操作を参照する。 -/
def refs (b : Bool) : Set (Declaration presentation) := {d | d = .sort () ∨ d = .total b}

/-- 頂点で読める操作がその被覆元に指定した一つに限られることを確認する。 -/
theorem vertex_iff (b i : Bool) : closure (refs b) ≤ diagram.vertex i ↔ b = i := by
  rw [closure_le_iff]
  constructor
  · intro h
    have hi : Declaration.total b ∈ (piece i).declarations := h (Or.inr rfl)
    rcases hi with h | h
    · cases h
    · cases h
      rfl
  · rintro rfl
    exact Set.Subset.rfl

/-- 定義16.1 の宣言交差上で読める Source の像を取った支持。 -/
def support := diagram.support refs q

/-- この実例の支持も可視部分セル系に渡せる。 -/
theorem support_mono : support.FaceMono := diagram.support_mono refs q

/-- どちらの被覆元も、それぞれに異なる操作で同じ値を支持する。 -/
theorem vertex_mem (i : Bool) : () ∈ support.v i :=
  ⟨i, (vertex_iff i i).mpr rfl, rfl⟩

/-- 二重交差ではループだけが共通の操作を含む。 -/
theorem edge_mem_iff (e : Bool × Bool) : () ∈ support.e e ↔ e.1 = false := by
  rw [support, diagram.mem_support_edge_iff]
  constructor
  · rintro ⟨b, _, h, k⟩
    exact ((vertex_iff b e.1).mp k).symm.trans ((vertex_iff b false).mp h)
  · intro h
    exact ⟨false, rfl, (vertex_iff false false).mpr rfl, (vertex_iff false e.1).mpr h.symm⟩

/-- 三重交差は三頂点に共通の操作がある場合に限って支持を持つ。 -/
theorem face_mem_iff (f : Bool × Bool) : () ∈ support.f f ↔ f.1 = false := by
  constructor
  · intro h
    exact (edge_mem_iff f).mp (support_mono.middle f h)
  · intro h
    have hf := (vertex_iff false false).mpr rfl
    exact ⟨false, (diagram.le_face_iff _ f).mpr
      ⟨hf, hf, (vertex_iff false f.1).mpr h.symm⟩, rfl⟩

/-- 定義16.1 の十分性だけでは、像の交差が共通の Source の像を越えうる。
同じラベルで、頂点支持の交差生成なら見える平行辺が宣言交差ではどちらも見えない。 -/
theorem spurious_edge (i : Bool) :
    (∃ t ∈ (Support.generated diagram.cells support.v).e (true, i),
      descend data.value q surjective label.1 t = label.2.val) ∧
    ¬ (∃ t ∈ support.e (true, i), descend data.value q surjective label.1 t = label.2.val) := by
  refine ⟨⟨(), ⟨vertex_mem false, vertex_mem true⟩, label_eq⟩, ?_⟩
  rintro ⟨⟨⟩, ht, _⟩
  exact Bool.false_ne_true ((edge_mem_iff (true, i)).mp ht).symm

end SHIGURE.Diagnostic.CoverExample
