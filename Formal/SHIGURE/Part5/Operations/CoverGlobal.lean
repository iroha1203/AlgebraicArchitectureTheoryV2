import Formal.SHIGURE.Part5.Operations.CoverSheaf

/-!
# 構成16.12　整合した局所状態と大域切断

## Implementation notes

頂点ごとの補正を貼り合わせた後も各頂点の値を追跡できるように、大域切断と
遷移を満たす頂点値の族の同値を与える。存在の同値だけではこの値を回収できない。
交差辺の座標には終点の表示を使う。始点からの制限も同じ値を与えることが
ちょうど構成16.12 のアフィン遷移の式になる。
-/

universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)

/-- 構成16.12 の貼り合わせ。各辺の両端、加法可換群と遷移値だけを使い、
大域切断を全てのアフィン遷移を満たす局所状態の族と同定する。 -/
def globalEquiv : States K ξ ⊤ ≃ {p : K.V → M // ∀ e, p (K.s e) + ξ e = p (K.t e)} where
  toFun p := ⟨fun v => stateAt K ξ p ⟨Sum.inl v, trivial⟩, fun e => by
    have h := stateAt_law K ξ p e trivial
    exact (h.1 trivial).symm.trans (h.2 trivial)⟩
  invFun p := ⟨fun x => Sum.elim p.val (p.val ∘ K.t) x.val, by
    apply (stateLaw_iff K ξ _).mpr
    exact fun e _ => ⟨fun _ => (p.property e).symm, fun _ => rfl⟩⟩
  left_inv p := by
    apply states_ext K ξ
    rintro ⟨v | e, _⟩
    · rfl
    · exact ((stateAt_law K ξ p e trivial).2 trivial).symm
  right_inv _ := rfl

/-- 構成16.12 の大域切断から各局所状態を読む `globalEquiv` の評価式。
切断に課した遷移条件は `stateAt_law` から従う。 -/
theorem globalEquiv_apply (p : States K ξ ⊤) (v : K.V) :
    (globalEquiv K ξ p).val v = stateAt K ξ p ⟨Sum.inl v, trivial⟩ := rfl

/-- 構成16.12 の遷移を満たす族を貼り合わせる `globalEquiv` の逆写像は
各頂点で元の局所状態を保つ。 -/
theorem globalEquiv_symm_apply
    (p : {p : K.V → M // ∀ e, p (K.s e) + ξ e = p (K.t e)}) (v : K.V) :
    stateAt K ξ ((globalEquiv K ξ).symm p) ⟨Sum.inl v, trivial⟩ = p.val v := rfl

/-- 構成16.12 の遷移を満たす族を `globalEquiv` の逆写像で貼り合わせると、
交差辺では終点の表示での局所状態が得られる。 -/
theorem globalEquiv_symm_edge
    (p : {p : K.V → M // ∀ e, p (K.s e) + ξ e = p (K.t e)}) (e : K.E) :
    stateAt K ξ ((globalEquiv K ξ).symm p) ⟨Sum.inr e, trivial⟩ = p.val (K.t e) := rfl

end SHIGURE.Diagnostic.Operation
