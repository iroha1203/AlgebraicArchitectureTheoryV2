import Formal.SHIGURE.Part5.Diagnostics.ImageSliceTotal

/-!
# 構成16.5　五つの係数射と成分制限の可換性

## Implementation notes

制限前の任意の係数族に対して等式を与える。始点や辺の添字には元の出現を使うことで依存する関数の型も揃える。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M K' M' : Cells.{u}} {m : CellMap K M} {n : CellMap K' M'}
namespace Slice
variable (r : Slice m n) (hm : m.Compatible) (hn : n.Compatible)

/-- 構成16.5 の成分の制限を頂点の係数に適用する。 -/
def res0 (c : M.V) : G0 n hn (r.j.v c) →ₗ[ℚ] G0 m hm c :=
  LinearMap.funLeft ℚ ℚ (r.phiMap hm hn c)

/-- 構成16.5 の成分の制限を辺の係数に適用する。 -/
def res1 (e : M.E) : G1 n hn (r.j.e e) →ₗ[ℚ] G1 m hm e :=
  LinearMap.funLeft ℚ ℚ (r.gammaMap hm hn e)

/-- 構成16.5 の成分の制限を面の係数に適用する。 -/
def res2 (b : M.F) : G2 n (r.j.f b) →ₗ[ℚ] G2 m b :=
  LinearMap.funLeft ℚ ℚ (r.face b)

/-- 構成16.5 の頂点係数の制限の成分式。 -/
theorem res0_apply (c : M.V) (x : G0 n hn (r.j.v c)) (u : Component (phi m hm c)) :
    r.res0 hm hn c x u = x (r.phiMap hm hn c u) := rfl

/-- 構成16.5 の辺係数の制限の成分式。 -/
theorem res1_apply (e : M.E) (x : G1 n hn (r.j.e e)) (u : Component (gamma m hm e)) :
    r.res1 hm hn e x u = x (r.gammaMap hm hn e u) := rfl

/-- 構成16.5 の面係数の制限の成分式。 -/
theorem res2_apply (b : M.F) (x : G2 n (r.j.f b)) (u : Psi m b) :
    r.res2 b x u = x (r.face b u) := rfl

/-- 構成16.5 の始点の係数射と制限は可換。 -/
theorem res_Src (x : ∀ c, G0 n hn c) (a : M.E) :
    r.res1 hm hn a (pullSrc n hn (r.j.e a) (x (M'.s (r.j.e a)))) =
      pullSrc m hm a (r.res0 hm hn (M.s a) (x (r.j.v (M.s a)))) := by
  funext b
  exact congrArg (fun v : Verts n hn => x v.1 v.2)
    (r.links_start hm hn ⟨a,b⟩)

/-- 構成16.5 の終点の係数射と制限は可換。 -/
theorem res_Tgt (x : ∀ c, G0 n hn c) (a : M.E) :
    r.res1 hm hn a (pullTgt n hn (r.j.e a) (x (M'.t (r.j.e a)))) =
      pullTgt m hm a (r.res0 hm hn (M.t a) (x (r.j.v (M.t a)))) := by
  funext b
  exact congrArg (fun v : Verts n hn => x v.1 v.2)
    (r.links_finish hm hn ⟨a,b⟩)

/-- 構成16.5 の辺 01の係数射と制限は可換。 -/
theorem res_01 (x : ∀ c, G1 n hn c) (a : M.F) :
    r.res2 a (pull01 n hn (r.j.f a) (x (M'.e01 (r.j.f a)))) =
      pull01 m hm a (r.res1 hm hn (M.e01 a) (x (r.j.e (M.e01 a)))) := by
  funext b
  exact congrArg (fun v : Links n hn => x v.1 v.2)
    (r.tiles_01 hm hn ⟨a,b⟩)

/-- 構成16.5 の辺 02の係数射と制限は可換。 -/
theorem res_02 (x : ∀ c, G1 n hn c) (a : M.F) :
    r.res2 a (pull02 n hn (r.j.f a) (x (M'.e02 (r.j.f a)))) =
      pull02 m hm a (r.res1 hm hn (M.e02 a) (x (r.j.e (M.e02 a)))) := by
  funext b
  exact congrArg (fun v : Links n hn => x v.1 v.2)
    (r.tiles_02 hm hn ⟨a,b⟩)

/-- 構成16.5 の辺 12の係数射と制限は可換。 -/
theorem res_12 (x : ∀ c, G1 n hn c) (a : M.F) :
    r.res2 a (pull12 n hn (r.j.f a) (x (M'.e12 (r.j.f a)))) =
      pull12 m hm a (r.res1 hm hn (M.e12 a) (x (r.j.e (M.e12 a)))) := by
  funext b
  exact congrArg (fun v : Links n hn => x v.1 v.2)
    (r.tiles_12 hm hn ⟨a,b⟩)

end Slice

end SHIGURE.Diagnostic.Image
