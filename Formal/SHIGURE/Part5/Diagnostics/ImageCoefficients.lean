import Formal.SHIGURE.Part5.Diagnostics.ImageMiddle
import Formal.SHIGURE.Part5.Diagnostics.CellDual
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Pi

/-!
# 構成16.5　順像係数系と順像係数複体の積表示

第16章 §16.3 の粗細セル比較を固定する。命題16.2 の整合条件が `hm` であり、
各持ち上げの存在や係数射の可逆性は仮定しない。係数は同節の有理数体を使う。

## Implementation notes

`middle` の関数加群を `LinearEquiv.piCurry` で粗セルごとの係数の積に移す。
別の複体を定義すると比較写像にも複体間の移送が必要になるため、二つの微分の
積表示を直接証明する。三頂点の整合性は頂点一つの局所係数について述べる。
二つの経路が指す粗頂点を `M.v0` 等で同定すると、持ち上げ成分の一致から従う。
-/

universe u

noncomputable section

namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5(2) の粗頂点係数。命題16.2 の比較から得た Φ の成分上の関数。 -/
abbrev G0 (c : M.V) := Component (phi m hm c) → ℚ

/-- 構成16.5(2) の粗辺係数。命題16.2 の比較から得た Γ の成分上の関数。 -/
abbrev G1 (e : M.E) := Component (gamma m hm e) → ℚ

/-- 構成16.5(2) の粗面係数。面の対応だけで定まる離散集合 Ψ 上の関数。 -/
abbrev G2 (b : M.F) := Psi m b → ℚ

/-- 構成16.5(3) の P⁰。命題16.2 の比較の中間セル系で頂点関数を積に移す。 -/
def equiv0 : (Verts m hm → ℚ) ≃ₗ[ℚ] (∀ c, G0 m hm c) :=
  LinearEquiv.piCurry ℚ (fun c (_ : Component (phi m hm c)) => ℚ)

/-- 構成16.5(3) の P¹。命題16.2 の比較の中間セル系で辺関数を積に移す。 -/
def equiv1 : (Links m hm → ℚ) ≃ₗ[ℚ] (∀ e, G1 m hm e) :=
  LinearEquiv.piCurry ℚ (fun e (_ : Component (gamma m hm e)) => ℚ)

/-- 構成16.5(3) の P²。面の対応から得た各 Ψ 上で面関数を読む。 -/
def equiv2 : (Tiles m → ℚ) ≃ₗ[ℚ] (∀ b, G2 m b) :=
  LinearEquiv.piCurry ℚ (fun b (_ : Psi m b) => ℚ)

/-- 構成16.5(3) の `equiv0` を任意の頂点成分で評価する。 -/
theorem equiv0_apply (x : Verts m hm → ℚ) (c : M.V) (a : Component (phi m hm c)) :
    equiv0 m hm x c a = x ⟨c, a⟩ := rfl

/-- 構成16.5(3) の `equiv1` を任意の辺成分で評価する。 -/
theorem equiv1_apply (z : Links m hm → ℚ) (e : M.E) (a : Component (gamma m hm e)) :
    equiv1 m hm z e a = z ⟨e, a⟩ := rfl

/-- 構成16.5(3) の `equiv2` を任意の面の持ち上げで評価する。 -/
theorem equiv2_apply (w : Tiles m → ℚ) (b : M.F) (f : Psi m b) :
    equiv2 m w b f = w ⟨b, f⟩ := rfl

/-- 構成16.5(3) の `equiv0` の逆写像を中間セル系の頂点で評価する。 -/
theorem equiv0_symm_apply (x : ∀ c, G0 m hm c) (v : Verts m hm) :
    (equiv0 m hm).symm x v = x v.1 v.2 := rfl

/-- 構成16.5(3) の `equiv1` の逆写像を中間セル系の辺で評価する。 -/
theorem equiv1_symm_apply (z : ∀ e, G1 m hm e) (a : Links m hm) :
    (equiv1 m hm).symm z a = z a.1 a.2 := rfl

/-- 構成16.5(3) の `equiv2` の逆写像を中間セル系の面で評価する。 -/
theorem equiv2_symm_apply (w : ∀ b, G2 m b) (f : Tiles m) :
    (equiv2 m).symm w f = w f.1 f.2 := rfl

/-- 構成16.5(2) の始点係数射。命題16.2 の比較から得た `src` に沿って引き戻す。 -/
def pullSrc (e : M.E) : G0 m hm (M.s e) →ₗ[ℚ] G1 m hm e :=
  LinearMap.funLeft ℚ ℚ (src m hm e)

/-- 構成16.5(2) の終点係数射。命題16.2 の比較から得た `tgt` に沿って引き戻す。 -/
def pullTgt (e : M.E) : G0 m hm (M.t e) →ₗ[ℚ] G1 m hm e :=
  LinearMap.funLeft ℚ ℚ (tgt m hm e)

/-- 構成16.5(2) の辺 01 の係数射。命題16.2 の面条件で持ち上げの辺が決まる。 -/
def pull01 (b : M.F) : G1 m hm (M.e01 b) →ₗ[ℚ] G2 m b :=
  LinearMap.funLeft ℚ ℚ fun f => (side01 m hm ⟨b, f⟩).2

/-- 構成16.5(2) の辺 02 の係数射。命題16.2 の面条件で持ち上げの辺が決まる。 -/
def pull02 (b : M.F) : G1 m hm (M.e02 b) →ₗ[ℚ] G2 m b :=
  LinearMap.funLeft ℚ ℚ fun f => (side02 m hm ⟨b, f⟩).2

/-- 構成16.5(2) の辺 12 の係数射。命題16.2 の面条件で持ち上げの辺が決まる。 -/
def pull12 (b : M.F) : G1 m hm (M.e12 b) →ₗ[ℚ] G2 m b :=
  LinearMap.funLeft ℚ ℚ fun f => (side12 m hm ⟨b, f⟩).2

/-- 構成16.5(2) の `pullSrc` の計算則。Γ の任意の成分で使える。 -/
theorem pullSrc_apply (e : M.E) (x : G0 m hm (M.s e)) (a : Component (gamma m hm e)) :
    pullSrc m hm e x a = x (src m hm e a) := rfl

/-- 構成16.5(2) の `pullTgt` の計算則。Γ の任意の成分で使える。 -/
theorem pullTgt_apply (e : M.E) (x : G0 m hm (M.t e)) (a : Component (gamma m hm e)) :
    pullTgt m hm e x a = x (tgt m hm e a) := rfl

/-- 構成16.5(2) の `pull01` の計算則。任意の持ち上げの辺 01 の成分で読む。 -/
theorem pull01_apply (b : M.F) (z : G1 m hm (M.e01 b)) (f : Psi m b) :
    pull01 m hm b z f = z (side01 m hm ⟨b, f⟩).2 := rfl

/-- 構成16.5(2) の `pull02` の計算則。任意の持ち上げの辺 02 の成分で読む。 -/
theorem pull02_apply (b : M.F) (z : G1 m hm (M.e02 b)) (f : Psi m b) :
    pull02 m hm b z f = z (side02 m hm ⟨b, f⟩).2 := rfl

/-- 構成16.5(2) の `pull12` の計算則。任意の持ち上げの辺 12 の成分で読む。 -/
theorem pull12_apply (b : M.F) (z : G1 m hm (M.e12 b)) (f : Psi m b) :
    pull12 m hm b z f = z (side12 m hm ⟨b, f⟩).2 := rfl

/-- 構成16.5(2) の整合性用補題。粗頂点と中間セル系の頂点の一致を局所評価へ移す。 -/
private theorem eval_eq {c d : M.V} (h : c = d)
    {a : Component (phi m hm c)} {b : Component (phi m hm d)}
    (g : (⟨c, a⟩ : Verts m hm) = ⟨d, b⟩) (x : G0 m hm c) :
    x a = (h ▸ x : G0 m hm d) b := by
  cases h
  cases g
  rfl

/-- 構成16.5(2) の頂点 0 の整合性。粗面の頂点の一致と `v0` を用いる。 -/
theorem pull_v0 (b : M.F) (x : G0 m hm (M.s (M.e01 b))) :
    pull01 m hm b (pullSrc m hm (M.e01 b) x) =
    pull02 m hm b (pullSrc m hm (M.e02 b) (M.v0 b ▸ x)) := by
  funext f
  exact eval_eq m hm (M.v0 b) (v0 m hm ⟨b, f⟩) x

/-- 構成16.5(2) の頂点 1 の整合性。粗面の頂点の一致と `v1` を用いる。 -/
theorem pull_v1 (b : M.F) (x : G0 m hm (M.t (M.e01 b))) :
    pull01 m hm b (pullTgt m hm (M.e01 b) x) =
    pull12 m hm b (pullSrc m hm (M.e12 b) (M.v1 b ▸ x)) := by
  funext f
  exact eval_eq m hm (M.v1 b) (v1 m hm ⟨b, f⟩) x

/-- 構成16.5(2) の頂点 2 の整合性。粗面の頂点の一致と `v2` を用いる。 -/
theorem pull_v2 (b : M.F) (x : G0 m hm (M.t (M.e02 b))) :
    pull02 m hm b (pullTgt m hm (M.e02 b) x) =
    pull12 m hm b (pullTgt m hm (M.e12 b) (M.v2 b ▸ x)) := by
  funext f
  exact eval_eq m hm (M.v2 b) (v2 m hm ⟨b, f⟩) x

/-- 構成16.5(3) の P⁰ → P¹ の積表示。命題16.2 の比較に対し定義16.1 の
中間セル系の微分は各粗辺で二つの係数射の差になる。 -/
theorem equiv1_d0 (x : Verts m hm → ℚ) (e : M.E) :
    equiv1 m hm ((middle m hm).d0 ℚ x) e =
      pullTgt m hm e (equiv0 m hm x (M.t e)) - pullSrc m hm e (equiv0 m hm x (M.s e)) := by
  funext a
  exact (middle m hm).d0_apply ℚ x ⟨e, a⟩

/-- 構成16.5(3) の P¹ → P² の積表示。命題16.2 の比較に対し定義16.1 の
中間セル系の微分は各粗面で三つの係数射の交代和になる。 -/
theorem equiv2_d1 (z : Links m hm → ℚ) (b : M.F) :
    equiv2 m ((middle m hm).d1 ℚ z) b =
      pull01 m hm b (equiv1 m hm z (M.e01 b)) - pull02 m hm b (equiv1 m hm z (M.e02 b)) +
        pull12 m hm b (equiv1 m hm z (M.e12 b)) := by
  funext f
  exact (middle m hm).d1_apply ℚ z ⟨b, f⟩

end SHIGURE.Diagnostic.Image
