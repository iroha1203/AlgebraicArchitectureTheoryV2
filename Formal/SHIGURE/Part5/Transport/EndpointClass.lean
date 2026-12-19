import Formal.SHIGURE.Part5.Transport.EndpointConj
import Formal.SHIGURE.Part5.Transport.EndpointQuotient
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# 定理15.12　端点の観測核による分類

## Implementation notes

直積の観測の核を両端の核の積と同一視し、比較と可換な元で割る。商には基点だけを指定し、群構造は使わない。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  (O : C ⥤ D) {X Y : C} (c : X ≅ Y)

/-- 定理15.12 の直積での観測核。 -/
theorem ker_project (A B : C) :
    (project O A B).ker = (invisible O A).prod (invisible O B) :=
  MonoidHom.ker_prodMap _ _

/-- 定理15.12 の K の表示。各端点の観測核の直積への同型。 -/
def pairEquiv (A B : C) : (project O A B).ker ≃* Pair O A B :=
  (MulEquiv.subgroupCongr (ker_project O A B)).trans (Subgroup.prodEquiv _ _)

/-- 定理15.12 の K の表示で、元の端点対は変わらない。 -/
theorem pairEquiv_val (a : (project O X Y).ker) :
    ((pairEquiv O X Y a).1.val, (pairEquiv O X Y a).2.val) = a.val := rfl

/-- 定理15.12 の適合条件は K においても元の端点対の可換性で測る。 -/
theorem pairEquiv_mem (a : (project O X Y).ker) :
    pairEquiv O X Y a ∈ compatible O c ↔ a.val.1.hom ≫ c.hom = c.hom ≫ a.val.2.hom :=
  mem_compatible O c _

/-- 定理15.12 の観測関手と同型に対する全単射 Ψ。 -/
def classify : (Pair O X Y ⧸ compatible O c) ≃ invisible O Y :=
  (Subgroup.quotientEquivOfEq (compatible_eq_graph O c)).trans (graphQuotient (transport O c))

/-- 定理15.12 の全単射の代表元での公式。 -/
theorem classify_apply (a : invisible O X) (b : invisible O Y) :
    classify O c ↑(a,b) = b * (transport O c a)⁻¹ :=
  graphQuotient_apply (transport O c) a b

/-- 定理15.12 の逆写像の代表元での公式。 -/
theorem classify_symm_apply (b : invisible O Y) :
    (classify O c).symm b = ↑((1 : invisible O X), b) := by
  apply (classify O c).symm_apply_eq.mpr
  rw [classify_apply, map_one, inv_one, mul_one]

/-- 定理15.12 の基点を右端の単位元へ送る。 -/
theorem classify_basepoint : classify O c ↑(1 : Pair O X Y) = 1 :=
  graphQuotient_basepoint (transport O c)

/-- 定理15.12 の一点判定。両側とも単位元から定まる点を持つ。 -/
theorem singleton_iff :
    Subsingleton (Pair O X Y ⧸ compatible O c) ↔ invisible O Y = ⊥ := by
  rw [(classify O c).subsingleton_congr]
  constructor
  · intro h
    exact eq_bot_iff.mpr fun x hx =>
      Subgroup.mem_bot.mpr (congrArg Subtype.val (h.elim (⟨x,hx⟩ : invisible O Y) 1))
  · intro h
    rw [h]
    infer_instance

end SHIGURE.Transport.Endpoint
