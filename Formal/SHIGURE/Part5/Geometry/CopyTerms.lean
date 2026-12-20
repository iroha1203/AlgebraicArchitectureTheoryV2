import Formal.SHIGURE.Part5.Geometry.CopyFamily

/-!
# 定理D.3　可視セルのコチェインのコピーごとの分解

## Implementation notes

異なるコピーに同じ値があれば、それらの大域ラベルは一致する。
そこでラベルだけを分ける代わりに、可視セルのコピー番号とその支持に現れる値から
局所ラベルを復元する。どの次数でも同じ操作なので、支持族を引数とする
`termEquiv` で一度だけ逆写像を構成する。定理D.3 の直和は有限なので、
各コピーのコチェインへの射影をもつ関数空間で表す。
-/

noncomputable section
universe v w
namespace SHIGURE.Diagnostic.Copies

variable {I : Type} {S : I → Type} {W : Type v}

section
variable (a : ∀ i, S i → W)

/-- 定理D.3 のコピーのラベルを、同じ値の大域ラベルに移す。
実現する Source は局所ラベルから得る。 -/
def insertLabel (i : I) (l : Label (fun _ : Unit => a i)) : Label (readings a) :=
  ⟨l.1, l.2.val, by
    obtain ⟨s, e⟩ := l.2.property
    exact ⟨⟨i, s⟩, e⟩⟩

/-- 定理D.3 の `insertLabel` の API。式の読み出し値を保つ。 -/
theorem insertLabel_value (i : I) (l : Label (fun _ : Unit => a i)) :
    (insertLabel a i l).2.val = l.2.val := rfl

/-- 定理D.3 の各次数の座標。定義16.1 の恒等 reading の可視部分型を用いる。 -/
private abbrev Seen {T X : Type} (b : Unit → T → W) (V : X → Set T) (l : Label b) :=
  {x // ∃ s ∈ V x, s ∈ labelSet b id Function.surjective_id l}

/-- 定理D.3 の座標の API。恒等 reading の十分性から定義16.1 の可視性を読み戻す。 -/
private theorem seen_value {T : Type} (b : Unit → T → W) (V : Set T) (l : Label b) :
    (∃ s ∈ V, s ∈ labelSet b id Function.surjective_id l) ↔ ∃ s ∈ V, b l.1 s = l.2.val :=
  exists_mem_labelSet_iff b id Function.surjective_id (fun _ _ _ e => congrArg _ e) l V

/-- 定理D.3 の座標の API。局所の支持で可視なら、同じコピーの像でも可視である。 -/
theorem seen_insert (i : I) (l : Label (fun _ : Unit => a i)) (V : Set (S i))
    (hv : ∃ s ∈ V, s ∈ labelSet (fun _ : Unit => a i) id Function.surjective_id l) :
    ∃ s ∈ Sigma.mk i '' V, s ∈ labelSet (readings a) id Function.surjective_id (insertLabel a i l) :=
  (seen_value _ _ _).mpr ((seen_iff a i V _).mpr ((seen_value _ _ _).mp hv))

variable {X : I → Type} (V : ∀ i, X i → Set (S i))

/-- 定理D.3 の座標の API。大域的な可視性から、セルと同じコピーに実現元を得る。 -/
private theorem seen_local (l : Label (readings a))
    (x : Seen (readings a) (fun x : Σ i, X i => Sigma.mk x.1 '' V x.1 x.2) l) :
    ∃ s ∈ V x.val.1 x.val.2, a x.val.1 s = l.2.val :=
  (seen_iff a _ _ _).mp ((seen_value _ _ _).mp x.property)

/-- 定理D.3 の各次数に共通の補助同型。局所ラベルの存在は `seen_local` から従う。 -/
private def termEquiv (Λ : Type w) [CommRing Λ] :
    (∀ l, Seen (readings a) (fun x : Σ i, X i => Sigma.mk x.1 '' V x.1 x.2) l → Λ) ≃ₗ[Λ]
      (∀ i l, Seen (fun _ : Unit => a i) (V i) l → Λ) where
  toFun f i l x := f (insertLabel a i l) ⟨⟨i, x.val⟩, seen_insert a i l _ x.property⟩
  invFun g l x :=
    g x.val.1 ⟨l.1, l.2.val, by
      obtain ⟨s, _, e⟩ := seen_local a V l x
      exact ⟨s, e⟩⟩
      ⟨x.val.2, (seen_value _ _ _).mpr (seen_local a V l x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

variable [Finite I] [∀ i, Finite (S i)] {K : I → Cells.{0}}
  (U : ∀ i, Support (K i) (S i)) (h : ∀ i, (U i).FaceMono)
  (a : ∀ i, S i → W) (Λ : Type w) [CommRing Λ]


/-- 定理D.3 の頂点関数の直和分解。構成16.8 の有限性と支持の包含を使う。 -/
def zeroEquiv :
    Family.C0 (diagram U h a).visible Λ ≃ₗ[Λ] (∀ i, Family.C0 (part U h a i).visible Λ) :=
  termEquiv a (X := fun i => (K i).V) (fun i => (U i).v) Λ

/-- 定理D.3 の `zeroEquiv` の API。コピー内で可視な頂点に番号を付けて評価する。 -/
theorem zeroEquiv_apply (x : Family.C0 (diagram U h a).visible Λ)
    (i : I) (l : Label (fun _ : Unit => a i)) (y : ((part U h a i).visible l).V) :
    zeroEquiv U h a Λ x i l y =
      x (insertLabel a i l) ⟨⟨i, y.val⟩, seen_insert a i l ((U i).v y.val) y.property⟩ := rfl

/-- 定理D.3 の辺関数の直和分解。構成16.8 の有限性と支持の包含を使う。 -/
def oneEquiv :
    Family.C1 (diagram U h a).visible Λ ≃ₗ[Λ] (∀ i, Family.C1 (part U h a i).visible Λ) :=
  termEquiv a (X := fun i => (K i).E) (fun i => (U i).e) Λ

/-- 定理D.3 の `oneEquiv` の API。コピー内で可視な辺に番号を付けて評価する。 -/
theorem oneEquiv_apply (x : Family.C1 (diagram U h a).visible Λ)
    (i : I) (l : Label (fun _ : Unit => a i)) (y : ((part U h a i).visible l).E) :
    oneEquiv U h a Λ x i l y =
      x (insertLabel a i l) ⟨⟨i, y.val⟩, seen_insert a i l ((U i).e y.val) y.property⟩ := rfl

/-- 定理D.3 の面関数の直和分解。構成16.8 の有限性と支持の包含を使う。 -/
def twoEquiv :
    Family.C2 (diagram U h a).visible Λ ≃ₗ[Λ] (∀ i, Family.C2 (part U h a i).visible Λ) :=
  termEquiv a (X := fun i => (K i).F) (fun i => (U i).f) Λ

/-- 定理D.3 の `twoEquiv` の API。コピー内で可視な面に番号を付けて評価する。 -/
theorem twoEquiv_apply (x : Family.C2 (diagram U h a).visible Λ)
    (i : I) (l : Label (fun _ : Unit => a i)) (y : ((part U h a i).visible l).F) :
    twoEquiv U h a Λ x i l y =
      x (insertLabel a i l) ⟨⟨i, y.val⟩, seen_insert a i l ((U i).f y.val) y.property⟩ := rfl

/-- 定理D.3 のコピーごとの第一微分。定義16.1 の符号付き端点差を保つ。 -/
theorem oneEquiv_d0 (x : Family.C0 (diagram U h a).visible Λ) (i : I) :
    oneEquiv U h a Λ (Family.d0 (diagram U h a).visible Λ x) i =
      Family.d0 (part U h a i).visible Λ (zeroEquiv U h a Λ x i) := by
  funext l e
  rw [oneEquiv_apply, Family.d0_apply, Cells.d0_apply, Family.d0_apply, Cells.d0_apply]
  rfl

/-- 定理D.3 のコピーごとの第二微分。定義16.1 の三辺の交代和を保つ。 -/
theorem twoEquiv_d1 (x : Family.C1 (diagram U h a).visible Λ) (i : I) :
    twoEquiv U h a Λ (Family.d1 (diagram U h a).visible Λ x) i =
      Family.d1 (part U h a i).visible Λ (oneEquiv U h a Λ x i) := by
  funext l f
  rw [twoEquiv_apply, Family.d1_apply, Cells.d1_apply, Family.d1_apply, Cells.d1_apply]
  rfl

end SHIGURE.Diagnostic.Copies
