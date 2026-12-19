import Formal.SHIGURE.Part5.Diagnostics.LawRead

/-!
# 定義16.1　評価の降下とラベルの支持

## Implementation notes

定義16.1 の評価の降下を添字ごとの合成等式で表す。全射性から一意性を、
十分性から代表元の選択に依存しないことを得る。有限性を使うのは標的とラベルを
数え上げる箇所だけで、各値域の有限性や Source の非空性は必要ない。

各ラベルの領域を reading の標的の部分集合とする。witnessの型を座標にすると
同じ値を読む複数のwitnessが同じセルに別々の座標を作ってしまう。部分集合ならば
命題16.2 の粗視化と支持制限を逆像と交差で同時に扱える。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic

variable {S L : Type u} {W : L → Type v} {T : Type*}
variable (value : ∀ l, S → W l) (q : S → T)

/-- 定義16.1 の API。指定式の値を評価族として取り出す。 -/
theorem ReadingData.value_apply (D : ReadingData S L W) (l : L) (s : S) :
    D.value l s = D.eval l (D.expr l) s := rfl

/-- 定義16.1 の API。有限 Source からの全射により標的の有限性を得る。 -/
theorem finite_target [Finite S] (hq : Function.Surjective q) : Finite T :=
  Finite.of_surjective q hq

/-- 定義16.1 の API。実現値のラベルは有限な添字と Source の組の全射像である。 -/
theorem finite_label [Finite L] [Finite S] : Finite (Label value) := by
  refine Finite.of_surjective
    (fun p : L × S => (⟨p.1, Set.rangeFactorization (value p.1) p.2⟩ : Label value)) ?_
  rintro ⟨l, w⟩
  obtain ⟨s, rfl⟩ := Set.rangeFactorization_surjective w
  exact ⟨(l, s), rfl⟩

/-- 定義16.1 の降下式。十分性から得た点ごとの復元を合成等式にする。 -/
theorem descend_comp (hq : Function.Surjective q) (h : Sufficient value q) (l : L) :
    descend value q hq l ∘ q = value l :=
  funext (descend_apply value q hq h l)

/-- 定義16.1 の一意性。全射上で評価を復元する候補は選んだ降下値と一致する。 -/
theorem descend_unique (hq : Function.Surjective q) (l : L) {g : T → W l}
    (hg : g ∘ q = value l) : g = descend value q hq l := by
  funext t
  exact (congrArg g (hq t).choose_spec).symm.trans (congrFun hg (hq t).choose)

/-- 定義16.1 の主張と逆向き。全射 reading が十分であることを各指定式の
一意な降下の存在で特徴づける。 -/
theorem sufficient_iff_existsUnique (hq : Function.Surjective q) :
    Sufficient value q ↔ ∀ l, ∃! g : T → W l, g ∘ q = value l := by
  constructor
  · intro h l
    exact ⟨descend value q hq l, descend_comp value q hq h l,
      fun _ hg => descend_unique value q hq l hg⟩
  · intro h l x y hxy
    obtain ⟨g, hg, _⟩ := h l
    rw [← hg]
    exact congrArg g hxy

/-- 定義16.1 の降下の全単射表示。全射に沿った引き戻しの像を
十分性で指定し、各添字の降下値を一つの族にまとめる。 -/
def descentEquiv (W : L → Type v) (q : S → T) (hq : Function.Surjective q) :
    {f : ∀ l, S → W l // Sufficient f q} ≃ (∀ l, T → W l) where
  toFun f := descend f.val q hq
  invFun g := ⟨fun l => g l ∘ q, fun l _ _ e => congrArg (g l) e⟩
  left_inv f := Subtype.ext (funext (descend_comp f.val q hq f.property))
  right_inv g := funext fun l =>
    (descend_unique (fun i => g i ∘ q) q hq l (g := g l) rfl).symm

/-- 定義16.1 の `descentEquiv` の API。順方向は全射に沿う評価の降下である。 -/
theorem descentEquiv_apply (hq : Function.Surjective q) (h : Sufficient value q) :
    descentEquiv W q hq ⟨value, h⟩ = descend value q hq := rfl

/-- 定義16.1 の `descentEquiv` の API。逆方向は各添字で全射と合成する。 -/
theorem descentEquiv_symm_apply (hq : Function.Surjective q) (g : ∀ l, T → W l) (l : L) :
    ((descentEquiv W q hq).symm g).val l = g l ∘ q := rfl

/-- 定義16.1 の API。十分な全射への降下前後でラベルの実現値は同じになる。 -/
theorem range_descend (hq : Function.Surjective q) (h : Sufficient value q) (l : L) :
    Set.range (descend value q hq l) = Set.range (value l) := by
  rw [← hq.range_comp (descend value q hq l), descend_comp value q hq h]

/-- 定義16.1 で可視性を判定する領域。各ラベルが指定する値の逆像を取る。 -/
def labelSet (hq : Function.Surjective q) (a : Label value) : Set T :=
  {t | descend value q hq a.1 t = a.2.val}

/-- 定義16.1 の `labelSet` の API。支持のwitnessを降下した評価式で検査する。 -/
theorem mem_labelSet (hq : Function.Surjective q) (a : Label value) (t : T) :
    t ∈ labelSet value q hq a ↔ descend value q hq a.1 t = a.2.val := Iff.rfl

/-- 定義16.1 の `labelSet` の API。十分な全射に沿って Source の値の条件に戻す。 -/
theorem preimage_labelSet (hq : Function.Surjective q) (h : Sufficient value q)
    (a : Label value) :
    q ⁻¹' labelSet value q hq a = {s | value a.1 s = a.2.val} := by
  ext s
  rw [Set.mem_preimage, mem_labelSet, descend_apply value q hq h]
  exact Iff.rfl

/-- 定義16.1 の `labelSet` の API。十分な全射の標的では実現値に必ずwitnessがある。 -/
theorem labelSet_nonempty (hq : Function.Surjective q) (h : Sufficient value q)
    (a : Label value) : (labelSet value q hq a).Nonempty := by
  have hw : a.2.val ∈ Set.range (descend value q hq a.1) :=
    (range_descend value q hq h a.1).symm ▸ a.2.property
  exact hw

/-- 定義16.1 の可視性の API。十分な全射のもと、セルの支持 `A` と指定値の
両方を満たすwitnessは一つの Source から選べる。 -/
theorem exists_mem_labelSet_iff (hq : Function.Surjective q) (h : Sufficient value q)
    (a : Label value) (A : Set T) :
    (∃ t ∈ A, t ∈ labelSet value q hq a) ↔ ∃ s, q s ∈ A ∧ value a.1 s = a.2.val := by
  constructor
  · rintro ⟨t, ht, hw⟩
    obtain ⟨s, rfl⟩ := hq t
    exact ⟨s, ht, (descend_apply value q hq h a.1 s).symm.trans hw⟩
  · rintro ⟨s, hs, hw⟩
    exact ⟨q s, hs, (descend_apply value q hq h a.1 s).trans hw⟩

variable {Tf Tc : Type*} {qf : S → Tf} {qc : S → Tc} {ρ : Tf → Tc}

/-- 命題16.2 の粗視化の API。粗側の全射性から粗視化自体の全射性を得る。 -/
theorem coarsen_surjective (hc : Function.Surjective qc) (e : qc = ρ ∘ qf) :
    Function.Surjective ρ :=
  Function.Surjective.of_comp (e ▸ hc : Function.Surjective (ρ ∘ qf))

/-- 命題16.2 の粗視化の API。細側の全射性から粗視化の一意性を得る。 -/
theorem coarsen_unique (hf : Function.Surjective qf) {ρ' : Tf → Tc}
    (e : qc = ρ ∘ qf) (e' : qc = ρ' ∘ qf) : ρ = ρ' :=
  hf.injective_comp_right (e.symm.trans e')

/-- 命題16.2 の `Sufficient` の API。粗側の十分性は細側にも引き継がれる。 -/
theorem Sufficient.of_coarsen {value : ∀ l, S → W l} (h : Sufficient value qc)
    (e : qc = ρ ∘ qf) : Sufficient value qf := by
  intro l x y hxy
  apply h
  rw [e]
  exact congrArg ρ hxy

/-- 命題16.2 の降下値の交換式。二つの全射と粗視化等式を用い、細側の十分性は
粗側から従うため、必要な十分性の仮定は粗側だけである。 -/
theorem descend_comp_coarsen (hf : Function.Surjective qf) (hc : Function.Surjective qc)
    (h : Sufficient value qc) (e : qc = ρ ∘ qf) (l : L) :
    descend value qc hc l ∘ ρ = descend value qf hf l := by
  apply descend_unique value qf hf
  exact (congrArg (fun r => descend value qc hc l ∘ r) e.symm).trans
    (descend_comp value qc hc h l)

/-- 命題16.2 の `labelSet` の API。十分な粗側と全射の分解から、同じラベルを
読む細側の領域を厳密な逆像として得る。 -/
theorem preimage_labelSet_coarsen (hf : Function.Surjective qf) (hc : Function.Surjective qc)
    (h : Sufficient value qc) (e : qc = ρ ∘ qf) (a : Label value) :
    ρ ⁻¹' labelSet value qc hc a = labelSet value qf hf a := by
  ext t
  rw [Set.mem_preimage, mem_labelSet, mem_labelSet]
  exact iff_of_eq (congrArg (· = a.2.val)
    (congrFun (descend_comp_coarsen value hf hc h e a.1) t))

/-- 命題16.2 の制限の API。粗支持を逆像へ移すとラベルとの交差も一致し、
両条件を満たす同じ可視性のwitnessを輸送できる。 -/
theorem preimage_labelSet_inter (hf : Function.Surjective qf) (hc : Function.Surjective qc)
    (h : Sufficient value qc) (e : qc = ρ ∘ qf) (a : Label value) (B : Set Tc) :
    ρ ⁻¹' (labelSet value qc hc a ∩ B) = labelSet value qf hf a ∩ ρ ⁻¹' B := by
  rw [Set.preimage_inter, preimage_labelSet_coarsen value hf hc h e]

end SHIGURE.Diagnostic
