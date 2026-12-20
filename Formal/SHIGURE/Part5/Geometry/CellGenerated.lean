import Formal.SHIGURE.Part5.Geometry.CellChange
import Formal.SHIGURE.Part5.Diagnostics.ImageCases

/-!
# 定理16.9　生成比較と基底変更の整合

## Implementation notes

構成16.8 は同じ Source 集合上の支持を使うため、命題16.2 の支持条件では
粗視化を恒等写像とする。任意の層を自由加群の基底で表すことはできないので、
像のあるセルでは粗側の射影を細側の支持へ制限し、退化したセルには零射を置く。
退化面では命題16.2 の整数零和から得た構成16.5 の三つの型を使う。
これにより退化セルの支持に包含を課さず、重複する辺の制限が相殺すると分かる。
-/

open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w v' w'
namespace SHIGURE.Diagnostic.CellSheaf

variable {S L : Type u} [Finite L]
  {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type v'} [Category.{w'} D] [Preadditive D] [HasFiniteBiproducts D]
  (F : L → (Set S)ᵒᵖ ⥤ C) (G : L → (Set S)ᵒᵖ ⥤ D)
  (T : C ⥤ D) [T.Additive] (e : ∀ l, F l ⋙ T ≅ G l)

section Term

variable {I J : Type u} [Finite I] [Finite J] (a : I → Set S) (b : J → Set S)
  (p : I → Option J) (d : ∀ i j, p i = some j → a i ⊆ b j)

/-- 命題16.2 の像の有無に応じた読み出し。支持条件は像を持つ場合だけに使う。 -/
private def component (W : Set S) (l : L) :
    (x : Option J) → (∀ j, x = some j → W ⊆ b j) → (term F b ⟶ (F l).obj (op W))
  | none, _ => 0
  | some j, h => read F b j l (h j rfl)

/-- 命題16.2 の支持条件から構成16.8 の一つの次数で比較を作る。 -/
private def termMap : term F b ⟶ term F a :=
  biproduct.lift (f := entries F a) fun i => component F b (a i.1) i.2 (p i.1) (d i.1)

/-- 命題16.2 で像のある成分の比較はその像への射影と制限の合成である。 -/
private theorem termMap_some (i : I) (l : L) {j : J} (q : p i = some j) :
    termMap F a b p d ≫ proj F a i l = read F b j l (d i j q) := by
  have aux (x : Option J) (h : ∀ k, x = some k → a i ⊆ b k) (r : x = some j) :
      component F b (a i) l x h = read F b j l (h j r) := by
    subst x
    rfl
  exact (biproduct.lift_π _ _).trans (aux _ (d i) q)

/-- 命題16.2 の退化セルの成分には支持に関係なく零射が入る。 -/
private theorem termMap_none (i : I) (l : L) (q : p i = none) :
    termMap F a b p d ≫ proj F a i l = 0 := by
  have aux (x : Option J) (h : ∀ k, x = some k → a i ⊆ b k) (r : x = none) :
      component F b (a i) l x h = 0 := by
    subst x
    rfl
  exact (biproduct.lift_π _ _).trans (aux _ (d i) q)

/-- 命題16.2 の支持包含に構成16.8 の面の包含を合成した場合の読み出し。 -/
private theorem termMap_read_some (i : I) (l : L) {W : Set S} (r : W ⊆ a i)
    {j : J} (q : p i = some j) :
    termMap F a b p d ≫ read F a i l r = read F b j l (r.trans (d i j q)) := by
  rw [read_eq, ← Category.assoc, termMap_some F a b p d i l q, read_map]

/-- 命題16.2 の退化セルの零成分は構成16.8 の制限後も零となる。 -/
private theorem termMap_read_none (i : I) (l : L) {W : Set S} (r : W ⊆ a i)
    (q : p i = none) :
    termMap F a b p d ≫ read F a i l r = 0 := by
  rw [read_eq, ← Category.assoc, termMap_none F a b p d i l q, Limits.zero_comp]

/-- 定理16.9 の各次数の生成比較との整合。補題D.1 に対応する制限の自然性と
逆像に対応する加法関手の零射保存を使う。 -/
private theorem termIso_hom_termMap :
    (termIso F G T e b).hom ≫ termMap G a b p d =
      T.map (termMap F a b p d) ≫ (termIso F G T e a).hom := by
  apply ext
  intro i l
  rw [Category.assoc, Category.assoc, termIso_hom_proj, ← Category.assoc (T.map _),
    ← T.map_comp]
  cases q : p i with
  | none =>
    rw [termMap_none G a b p d i l q, termMap_none F a b p d i l q,
      T.map_zero, Limits.comp_zero, Limits.zero_comp]
  | some j =>
    rw [termMap_some G a b p d i l q, termMap_some F a b p d i l q, termIso_hom_read]

end Term

variable {K M : Cells.{u}} (U : Support K S) (hU : U.FaceMono) (V : Support M S)
  (hV : V.FaceMono) (m : CellMap K M) (hm : m.Compatible) (hs : m.MapsSupport id U V)

/-- 命題16.2 の頂点は常に像を持ち、条件 3 がその支持包含を与える。 -/
private theorem vertex_support (hs : m.MapsSupport id U V) (i : K.V) (j : M.V)
    (q : some (m.v i) = some j) : U.v i ⊆ V.v j := by
  cases q
  exact hs.vertex i

include hm in
/-- 命題16.2 の辺の整合性を構成16.8 の端点差に適用する。
退化辺では両端からの制限が一致する。 -/
private theorem vertexMap_d₀ :
    termMap F U.v V.v (fun i => some (m.v i)) (vertex_support U V m hs) ≫ d₀ F U hU =
      d₀ F V hV ≫ termMap F U.e V.e m.e hs.edge := by
  apply ext
  intro i l
  rw [Category.assoc, d₀_proj, Preadditive.comp_sub,
    termMap_read_some F U.v V.v (fun j => some (m.v j)) _ (K.t i) l _ rfl,
    termMap_read_some F U.v V.v (fun j => some (m.v j)) _ (K.s i) l _ rfl,
    Category.assoc]
  cases q : m.e i with
  | none =>
    rw [termMap_none _ _ _ _ _ _ _ q, Limits.comp_zero, sub_eq_zero]
    exact read_congr _ _ _ _ _ (hm.collapse i q).symm
  | some j =>
    rw [termMap_some _ _ _ _ _ _ _ q, d₀_read]
    obtain ⟨h₀, h₁⟩ := hm.edge i j q
    exact congrArg₂ (· - ·) (read_congr _ _ _ _ _ h₁) (read_congr _ _ _ _ _ h₀)

/-- 構成16.8 の交代和を面の支持の部分集合で読む。制限は各辺からの制限と合成する。 -/
private theorem d₁_read (i : K.F) (l : L) {W : Set S} (r : W ⊆ U.f i) :
    d₁ F U hU ≫ read F U.f i l r =
      read F U.e (K.e01 i) l (r.trans (hU.first i)) -
        read F U.e (K.e02 i) l (r.trans (hU.middle i)) +
        read F U.e (K.e12 i) l (r.trans (hU.last i)) := by
  rw [read_eq, ← Category.assoc, d₁_proj, Preadditive.add_comp, Preadditive.sub_comp,
    read_map, read_map, read_map]

include hm in
/-- 命題16.2 の面の整合性を構成16.8 の交代和に適用する。
退化面では構成16.5 の分類により同じ辺からの制限が逆符号で現れる。 -/
private theorem edgeMap_d₁ :
    termMap F U.e V.e m.e hs.edge ≫ d₁ F U hU =
      d₁ F V hV ≫ termMap F U.f V.f m.f hs.face := by
  apply ext
  intro i l
  rw [Category.assoc, d₁_proj, Preadditive.comp_add, Preadditive.comp_sub, Category.assoc]
  cases q : m.f i with
  | none =>
    rw [termMap_none _ _ _ _ _ _ _ q, Limits.comp_zero]
    rcases Image.face_cases m hm i q with ⟨x,y,z⟩ | ⟨j,x,y,z⟩ | ⟨j,x,y,z⟩
    · rw [termMap_read_none _ _ _ _ _ _ _ _ x, termMap_read_none _ _ _ _ _ _ _ _ y,
        termMap_read_none _ _ _ _ _ _ _ _ z, sub_self, add_zero]
    · rw [termMap_read_none _ _ _ _ _ _ _ _ x, termMap_read_some _ _ _ _ _ _ _ _ y,
        termMap_read_some _ _ _ _ _ _ _ _ z, zero_sub, neg_add_cancel]
    · rw [termMap_read_some _ _ _ _ _ _ _ _ x, termMap_read_some _ _ _ _ _ _ _ _ y,
        termMap_read_none _ _ _ _ _ _ _ _ z, sub_self, add_zero]
  | some j =>
    obtain ⟨x,y,z⟩ := hm.face i j q
    rw [termMap_some _ _ _ _ _ _ _ q, d₁_read, termMap_read_some _ _ _ _ _ _ _ _ x,
      termMap_read_some _ _ _ _ _ _ _ _ y, termMap_read_some _ _ _ _ _ _ _ _ z]

/-- 定理16.9 に現れる命題16.2 の生成比較。構成16.8 の二つの面単調な支持と
命題16.2 のセルおよび支持の整合性から層複体の射を作る。 -/
def generated : complex F V hV ⟶ complex F U hU :=
  Three.map (A := short F V hV) (B := short F U hU)
    ⟨termMap F U.v V.v (fun i => some (m.v i)) (vertex_support U V m hs),
      termMap F U.e V.e m.e hs.edge, termMap F U.f V.f m.f hs.face,
      vertexMap_d₀ F U hU V hV m hm hs, edgeMap_d₁ F U hU V hV m hm hs⟩

/-- 命題16.2 の頂点比較の成分式。頂点の支持包含は条件 3 による。 -/
theorem generated_zero_proj (i : K.V) (l : L) :
    (generated F U hU V hV m hm hs).f 0 ≫ proj F U.v i l =
      read F V.v (m.v i) l (hs.vertex i) :=
  termMap_some F U.v V.v (fun j => some (m.v j)) (vertex_support U V m hs) i l rfl

/-- 命題16.2 の非退化辺の成分式。条件 3 により像の辺から制限できる。 -/
theorem generated_one_proj_some (i : K.E) (l : L) {j : M.E} (q : m.e i = some j) :
    (generated F U hU V hV m hm hs).f 1 ≫ proj F U.e i l =
      read F V.e j l (hs.edge i j q) :=
  termMap_some F U.e V.e m.e hs.edge i l q

/-- 命題16.2 の退化辺の成分式。像がなければその成分は零射である。 -/
theorem generated_one_proj_none (i : K.E) (l : L) (q : m.e i = none) :
    (generated F U hU V hV m hm hs).f 1 ≫ proj F U.e i l = 0 :=
  termMap_none F U.e V.e m.e hs.edge i l q

/-- 命題16.2 の非退化面の成分式。条件 3 により像の面から制限できる。 -/
theorem generated_two_proj_some (i : K.F) (l : L) {j : M.F} (q : m.f i = some j) :
    (generated F U hU V hV m hm hs).f 2 ≫ proj F U.f i l =
      read F V.f j l (hs.face i j q) :=
  termMap_some F U.f V.f m.f hs.face i l q

/-- 命題16.2 の退化面の成分式。三辺の像の有無にかかわらず零射となる。 -/
theorem generated_two_proj_none (i : K.F) (l : L) (q : m.f i = none) :
    (generated F U hU V hV m hm hs).f 2 ≫ proj F U.f i l = 0 :=
  termMap_none F U.f V.f m.f hs.face i l q

/-- 定理16.9 の生成比較との整合。補題D.1 に対応する支持上の自然同型と
逆像の加法性から、命題16.2 のセル対応が誘導する比較射との可換性を得る。 -/
theorem complexIso_hom_generated :
    (complexIso F G T e V hV).hom ≫ generated G U hU V hV m hm hs =
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (generated F U hU V hV m hm hs) ≫
        (complexIso F G T e U hU).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | 0 =>
    exact termIso_hom_termMap F G T e U.v V.v (fun i => some (m.v i))
      (vertex_support U V m hs)
  | 1 => exact termIso_hom_termMap F G T e U.e V.e m.e hs.edge
  | 2 => exact termIso_hom_termMap F G T e U.f V.f m.f hs.face
  | .ofNat (_n + 3) => exact (isZero_zero D).eq_of_tgt _ _
  | .negSucc _n => exact (isZero_zero D).eq_of_tgt _ _

end SHIGURE.Diagnostic.CellSheaf
