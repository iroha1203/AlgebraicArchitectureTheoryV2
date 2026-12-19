import Formal.SHIGURE.Part5.Transport.MarkedAut
import Mathlib.Algebra.Group.Graph
import Mathlib.GroupTheory.Coset.Defs

/-!
# 定理15.12　端点観測核と適合条件

## Implementation notes

左右の自己同型群の直積における観測核と、左右それぞれの観測核の直積を区別する。後者の中で正方形が可換な元を取り出す。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  (O : C ⥤ D) {X Y : C} (c : X ≅ Y)

open Normalization.Marked

/-- 定理15.12 の各端点の観測核。 -/
abbrev invisible (A : C) := (O.mapAut A).ker

/-- 定理15.12 の二つの端点での観測準同型。 -/
def project (A B : C) := (O.mapAut A).prodMap (O.mapAut B)

/-- 定理15.12 の直積の観測は各端点に観測関手を適用する。 -/
theorem project_apply (g : Aut X × Aut Y) :
    project O X Y g = (O.mapIso g.1, O.mapIso g.2) := rfl

/-- 定理15.12 の左右の核の直積。 -/
abbrev Pair (A B : C) := invisible O A × invisible O B

/-- 定理15.12 の適合部分群 L。定義15.7 と同じ可換条件で切り出す。 -/
def compatible : Subgroup (Pair O X Y) :=
  preserving c.hom ((invisible O X).subtype.comp (MonoidHom.fst _ _))
    ((invisible O Y).subtype.comp (MonoidHom.snd _ _))

/-- 定理15.12 の適合部分群の所属条件。 -/
theorem mem_compatible (g : Pair O X Y) : g ∈ compatible O c ↔
    g.1.val.hom ≫ c.hom = c.hom ≫ g.2.val.hom := Iff.rfl

end SHIGURE.Transport.Endpoint
