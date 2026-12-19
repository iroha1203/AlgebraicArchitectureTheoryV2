import Formal.SHIGURE.Part5.Diagnostics.BlockMatrix

/-!
# 定理16.6　粗頂点別の垂直チェイン

## Implementation notes

構成16.5(1) の `phi` と同じく、辺では始点、面では第零頂点の像で所属先を決める。
この添字の分割だけには命題16.2 の写像データを使う。他の頂点の像との一致は
`phi` で整合条件から従う。成分で割ると個々の生成元が失われるため、ここでは
各出現を保つ依存和に添字を移す。定義16.1 の粗頂点の有限性により、定理16.6
の直和を積で表し、各成分を元の係数の評価で計算する。
-/

open Finsupp
open scoped Classical

universe u

noncomputable section
namespace SHIGURE.Diagnostic.Image

variable {K M : Cells.{u}} (m : CellMap K M)

/-- 定理16.6 の次数 0 の添字。構成16.5 の頂点写像で分ける。 -/
def vertexSigma : K.V ≃ Σ c, OverVertex m c :=
  (Equiv.sigmaFiberEquiv m.v).symm

/-- 定理16.6 の A の列添字。構成16.5 の退化辺を始点の像で分ける。 -/
def verticalEdgeSigma : VerticalEdge m ≃ Σ c, OverVertical m c :=
  (Equiv.sigmaFiberEquiv fun a : VerticalEdge m => m.v (K.s a.val)).symm.trans
    (Equiv.sigmaCongrRight fun c => Equiv.subtypeSubtypeEquivSubtypeInter
      (fun a => m.e a = none) (fun a => m.v (K.s a) = c))

/-- 定理16.6 の V の列添字。構成16.5 の垂直面を第零頂点の像で分ける。 -/
def verticalFaceSigma : VerticalFace m ≃ Σ c, OverFace m c :=
  (Equiv.sigmaFiberEquiv fun f : VerticalFace m => m.v (K.s (K.e01 f.val))).symm.trans
    (Equiv.sigmaCongrRight fun c => Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f => m.f f = none ∧ m.e (K.e02 f) = none) (fun f => m.v (K.s (K.e01 f)) = c))

/-- 構成16.5 の頂点の所属先を `vertexSigma` で読む。 -/
theorem vertexSigma_apply (v : K.V) :
    vertexSigma m v = ⟨m.v v, v, rfl⟩ := rfl

/-- 構成16.5 の粗頂点上の頂点を `vertexSigma` で原始添字へ戻す。 -/
theorem vertexSigma_symm_apply (c : M.V) (v : OverVertex m c) :
    (vertexSigma m).symm ⟨c, v⟩ = v.val := rfl

/-- 構成16.5 の垂直辺の所属先を `verticalEdgeSigma` で読む。 -/
theorem verticalEdgeSigma_apply (a : VerticalEdge m) :
    verticalEdgeSigma m a = ⟨m.v (K.s a.val), a.val, a.property, rfl⟩ := rfl

/-- 構成16.5 の粗頂点上の垂直辺を `verticalEdgeSigma` で原始添字へ戻す。 -/
theorem verticalEdgeSigma_symm_apply (c : M.V) (a : OverVertical m c) :
    (verticalEdgeSigma m).symm ⟨c, a⟩ = ⟨a.val, a.property.1⟩ := rfl

/-- 構成16.5 の垂直面の所属先を `verticalFaceSigma` で読む。 -/
theorem verticalFaceSigma_apply (f : VerticalFace m) :
    verticalFaceSigma m f = ⟨m.v (K.s (K.e01 f.val)), f.val, f.property, rfl⟩ := rfl

/-- 構成16.5 の粗頂点上の垂直面を `verticalFaceSigma` で原始添字へ戻す。 -/
theorem verticalFaceSigma_symm_apply (c : M.V) (f : OverFace m c) :
    (verticalFaceSigma m).symm ⟨c, f⟩ = ⟨f.val, f.property.1⟩ := rfl

section

variable {I X : Type*} {Y : I → Type*} [Finite I] (e : X ≃ Σ i, Y i)

/-- 定理16.6 の有限直和の補助同型。定義16.1 の有限性から列挙を得る。 -/
private def splitFiber : Chains X ≃ₗ[ℚ] (∀ i, Chains (Y i)) :=
  letI := Fintype.ofFinite I
  (Finsupp.domLCongr e).trans (sigmaFinsuppLEquivPiFinsupp ℚ)

/-- 定理16.6 の `splitFiber` の生成元公式。有限和の一成分だけに係数が現れる。 -/
private theorem splitFiber_single (x : X) (q : ℚ) :
    splitFiber e (single x q) = Pi.single (e x).1 (single (e x).2 q) := by
  letI := Fintype.ofFinite I
  rw [splitFiber, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  funext i
  ext y
  rw [sigmaFinsuppLEquivPiFinsupp_apply]
  by_cases hi : i = (e x).1
  · subst i
    rw [Pi.single_eq_same]
    exact single_apply_left sigma_mk_injective _ _ _
  · rw [Pi.single_eq_of_ne hi, single_eq_of_ne (fun h => hi (congrArg Sigma.fst h))]
    rfl

/-- 定理16.6 の `splitFiber` の逆の生成元公式。有限直和の包含を原始添字に戻す。 -/
private theorem splitFiber_symm_single (i : I) (y : Y i) (q : ℚ) :
    (splitFiber e).symm (Pi.single i (single y q)) = single (e.symm ⟨i, y⟩) q := by
  apply (splitFiber e).symm_apply_eq.mpr
  rw [splitFiber_single, e.apply_symm_apply]

end

/-- 定理16.6 の頂点の直和表示。構成16.5 の添字と粗頂点の有限性を使う。 -/
def splitVertex : Chains K.V ≃ₗ[ℚ] (∀ c, Chains (OverVertex m c)) :=
  splitFiber (vertexSigma m)

/-- 定理16.6 の `splitVertex` を構成16.5 の一つの頂点で評価する。 -/
theorem splitVertex_apply (z : Chains K.V) (c : M.V) (v : OverVertex m c) :
    splitVertex m z c v = z v.val := rfl

/-- 定理16.6 の `splitVertex` の逆を構成16.5 の元の頂点で評価する。 -/
theorem splitVertex_symm_apply (z : ∀ c, Chains (OverVertex m c)) (v : K.V) :
    (splitVertex m).symm z v = z (m.v v) ⟨v, rfl⟩ := rfl

/-- 定理16.6 の `splitVertex` による構成16.5 の頂点の生成元の像。 -/
theorem splitVertex_single (v : K.V) (q : ℚ) :
    splitVertex m (single v q) =
      Pi.single (m.v v) (single ⟨v, rfl⟩ q) :=
  splitFiber_single (vertexSigma m) v q

/-- 定理16.6 の `splitVertex` の逆による構成16.5 の局所頂点の生成元の像。 -/
theorem splitVertex_symm_single (c : M.V) (v : OverVertex m c) (q : ℚ) :
    (splitVertex m).symm (Pi.single c (single v q)) = single v.val q :=
  splitFiber_symm_single (vertexSigma m) c v q

/-- 定理16.6 の垂直辺の直和表示。構成16.5 の添字と粗頂点の有限性を使う。 -/
def splitEv : Ev m ≃ₗ[ℚ] (∀ c, Chains (OverVertical m c)) :=
  splitFiber (verticalEdgeSigma m)

/-- 定理16.6 の `splitEv` を構成16.5 の一つの垂直辺で評価する。 -/
theorem splitEv_apply (z : Ev m) (c : M.V) (a : OverVertical m c) :
    splitEv m z c a = z ⟨a.val, a.property.1⟩ := rfl

/-- 定理16.6 の `splitEv` の逆を構成16.5 の元の垂直辺で評価する。 -/
theorem splitEv_symm_apply (z : ∀ c, Chains (OverVertical m c)) (a : VerticalEdge m) :
    (splitEv m).symm z a = z (m.v (K.s a.val)) ⟨a.val, a.property, rfl⟩ := rfl

/-- 定理16.6 の `splitEv` による構成16.5 の垂直辺の生成元の像。 -/
theorem splitEv_single (a : VerticalEdge m) (q : ℚ) :
    splitEv m (single a q) =
      Pi.single (m.v (K.s a.val)) (single ⟨a.val, a.property, rfl⟩ q) :=
  splitFiber_single (verticalEdgeSigma m) a q

/-- 定理16.6 の `splitEv` の逆による構成16.5 の局所垂直辺の生成元の像。 -/
theorem splitEv_symm_single (c : M.V) (a : OverVertical m c) (q : ℚ) :
    (splitEv m).symm (Pi.single c (single a q)) = single ⟨a.val, a.property.1⟩ q :=
  splitFiber_symm_single (verticalEdgeSigma m) c a q

/-- 定理16.6 の垂直面の直和表示。構成16.5 の添字と粗頂点の有限性を使う。 -/
def splitFv : Fv m ≃ₗ[ℚ] (∀ c, Chains (OverFace m c)) :=
  splitFiber (verticalFaceSigma m)

/-- 定理16.6 の `splitFv` を構成16.5 の一つの垂直面で評価する。 -/
theorem splitFv_apply (z : Fv m) (c : M.V) (f : OverFace m c) :
    splitFv m z c f = z ⟨f.val, f.property.1⟩ := rfl

/-- 定理16.6 の `splitFv` の逆を構成16.5 の元の垂直面で評価する。 -/
theorem splitFv_symm_apply (z : ∀ c, Chains (OverFace m c)) (f : VerticalFace m) :
    (splitFv m).symm z f = z (m.v (K.s (K.e01 f.val))) ⟨f.val, f.property, rfl⟩ := rfl

/-- 定理16.6 の `splitFv` による構成16.5 の垂直面の生成元の像。 -/
theorem splitFv_single (f : VerticalFace m) (q : ℚ) :
    splitFv m (single f q) =
      Pi.single (m.v (K.s (K.e01 f.val))) (single ⟨f.val, f.property, rfl⟩ q) :=
  splitFiber_single (verticalFaceSigma m) f q

/-- 定理16.6 の `splitFv` の逆による構成16.5 の局所垂直面の生成元の像。 -/
theorem splitFv_symm_single (c : M.V) (f : OverFace m c) (q : ℚ) :
    (splitFv m).symm (Pi.single c (single f q)) = single ⟨f.val, f.property.1⟩ q :=
  splitFiber_symm_single (verticalFaceSigma m) c f q

end SHIGURE.Diagnostic.Image
