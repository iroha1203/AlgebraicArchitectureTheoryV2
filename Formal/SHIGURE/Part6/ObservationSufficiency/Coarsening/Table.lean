import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Partition

/-!
# 構成20.8　原始表、商 reading、商グラフ、商支持

## Implementation notes

同型の前後で三つの添字型を変えられるよう一つの表にまとめる。
辺は順序対に対する判定で指定し、商でも同じ型の表を作る。出現ごとに辺名を
残すと、合併後に平行な二つの像を異なる座標として数えてしまう。
支持の存在条件は商頂点ごとに計算し、辺ではその計算結果を両端で照合する。
-/

namespace SHIGURE.Coarsening

universe u

/-- 構成20.8 の入力。三つの有限集合と reading、無ループ単純有向辺、非空支持を持つ。 -/
structure Table where
  /-- reading の入力となる有限集合。 -/
  S : Type u
  /-- reading の全射像。 -/
  T : Type u
  /-- グラフの頂点集合。 -/
  V : Type u
  /-- 入力の有限列挙。 -/
  [finiteS : Fintype S]
  /-- 値の有限列挙。 -/
  [finiteT : Fintype T]
  /-- 頂点の有限列挙。 -/
  [finiteV : Fintype V]
  /-- 入力の等号判定。 -/
  [eqS : DecidableEq S]
  /-- 値の等号判定。 -/
  [eqT : DecidableEq T]
  /-- 頂点の等号判定。 -/
  [eqV : DecidableEq V]
  /-- 構成20.8 の入力の非空性。値の非空性も reading から従う。 -/
  [nonemptyS : Nonempty S]
  /-- 構成20.8 の頂点の非空性。 -/
  [nonemptyV : Nonempty V]
  /-- 表で与える reading。 -/
  read : S → T
  /-- どの値も実現される。 -/
  surj : Function.Surjective read
  /-- 始点、終点の順で指定した原始辺。 -/
  edge : V → V → Prop
  /-- 原始辺表の所属判定。 -/
  [edgeDec : DecidableRel edge]
  /-- 構成20.8 の無ループ条件。 -/
  noLoop : ∀ v, ¬ edge v v
  /-- 頂点支持。 -/
  support : V → T → Prop
  /-- 頂点支持表の所属判定。 -/
  [supportDec : ∀ v t, Decidable (support v t)]
  /-- 各頂点を支持する値がある。 -/
  supported : ∀ v, ∃ t, support v t

namespace Table

attribute [instance] finiteS finiteT finiteV eqS eqT eqV nonemptyS nonemptyV edgeDec supportDec

variable (M : Table.{u})

/-- 構成20.8 の値の非空性を reading の定義域から得る。 -/
instance : Nonempty M.T := Nonempty.map M.read inferInstance

/-- 構成20.8 の候補。積順序で右ほど粗い。 -/
abbrev Candidate := Partition M.T × Partition M.V

/-- 候補の包含を値と頂点に分ける。 -/
theorem le_iff {R Q : M.Candidate} :
    R ≤ Q ↔ (∀ t u, R.1.rel t u → Q.1.rel t u) ∧
      (∀ v w, R.2.rel v w → Q.2.rel v w) :=
  and_congr Partition.le_iff Partition.le_iff

/-- 構成20.8 の候補に任意の二つの同値関係が出現する。 -/
theorem exists_candidate (t : Setoid M.T) (v : Setoid M.V) :
    ∃ R : M.Candidate, R.1.rel = t ∧ R.2.rel = v := by
  obtain ⟨p, hp⟩ := Partition.exists_rel t
  obtain ⟨q, hq⟩ := Partition.exists_rel v
  exact ⟨(p, q), hp, hq⟩

/-- 構成20.8 の辺支持。商に適用すると商頂点の支持を交差する。 -/
def edgeSupport (v w : M.V) : Set M.T := {t | M.support v t ∧ M.support w t}

/-- `edgeSupport` の所属は同一の値による両端の支持を要求する。 -/
theorem mem_edgeSupport {v w : M.V} {t : M.T} :
    t ∈ M.edgeSupport v w ↔ M.support v t ∧ M.support w t := Iff.rfl

variable (R : M.Candidate)

/-- 構成20.8 の商表。辺の存在は縮約されない像の存在で決まり、支持は各類で合併する。 -/
def quotient : Table.{u} where
  S := M.S
  T := R.1.Class
  V := R.2.Class
  nonemptyV := Nonempty.map R.2.proj M.nonemptyV
  read := R.1.proj ∘ M.read
  surj := R.1.surjective.comp M.surj
  edge a b := a ≠ b ∧ ∃ v w, M.edge v w ∧ R.2.proj v = a ∧ R.2.proj w = b
  edgeDec := fun _ _ => by infer_instance
  noLoop _ h := h.1 rfl
  support a b := ∃ v t, M.support v t ∧ R.2.proj v = a ∧ R.1.proj t = b
  supportDec := fun _ _ => by infer_instance
  supported a := by
    obtain ⟨v, rfl⟩ := R.2.surjective a
    obtain ⟨t, ht⟩ := M.supported v
    exact ⟨R.1.proj t, v, t, ht, rfl, rfl⟩

/-- 構成20.8 の商 reading と値の商写像の可換性。 -/
theorem quotient_read (s : M.S) :
    (M.quotient R).read s = R.1.proj (M.read s) := rfl

/-- 構成20.8 の商頂点の支持の所属条件。 -/
theorem quotient_support {a : R.2.Class} {b : R.1.Class} :
    (M.quotient R).support a b ↔
      ∃ v t, M.support v t ∧ R.2.proj v = a ∧ R.1.proj t = b := Iff.rfl

/-- 商辺には異なる両端と、向きの一致する原始辺の持ち上げが必要十分。 -/
theorem quotient_edge {a b : R.2.Class} :
    (M.quotient R).edge a b ↔
      a ≠ b ∧ ∃ v w, M.edge v w ∧ R.2.proj v = a ∧ R.2.proj w = b := Iff.rfl

/-- 構成20.8 の頂点支持の像の包含。 -/
theorem maps_support {v : M.V} {t : M.T} (h : M.support v t) :
    (M.quotient R).support (R.2.proj v) (R.1.proj t) :=
  ⟨v, t, h, rfl, rfl⟩

/-- 構成20.8 の辺支持でも同じ商値を使って両端の所属を保つ。 -/
theorem maps_edgeSupport {v w : M.V} {t : M.T} (h : t ∈ M.edgeSupport v w) :
    R.1.proj t ∈ (M.quotient R).edgeSupport (R.2.proj v) (R.2.proj w) :=
  ⟨M.maps_support R h.1, M.maps_support R h.2⟩

end Table
end SHIGURE.Coarsening
