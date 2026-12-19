import Formal.SHIGURE.Part5.Diagnostics.GlobalMiddle
import Formal.SHIGURE.Part5.Diagnostics.GlobalQuot

/-!
# 定理16.25　短完全列の比較から得る蛇の連結射

## Implementation notes

式(16.24b) の二つの長完全列から、局所同型を仮定する前に蛇の列を作る。右端の p の単射性は局所同型時に得る。一般の第一射の単射性には粗側の j の単射性だけで足りる。二種類の連結射を区別し、蛇の列の代表元を同じ領域の j と t で記述する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect
namespace Global.Snake

/-- 定理16.25 の蛇の列の第一射は、左の正方形と粗側の j の単射性だけで単射。 -/
theorem onKer_injective {k A B D E : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]
    (j : A →ₗ[k] B) (j' : D →ₗ[k] E) (q : A →ₗ[k] D) (u : B →ₗ[k] E)
    (hj : Function.Injective j) (a : ∀ x, u (j x) = j' (q x)) :
    Function.Injective (onKer j j' q u a) :=
  fun _ _ h => Subtype.ext (hj (congrArg Subtype.val h))

end Global.Snake

namespace Area
variable (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)
    (ha : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv A))
    (hb : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv B))

/-- 定理16.25 の一般比較での第一射の単射性。粗側の完全列と比較の自然性を使う。 -/
theorem snake_first_injective :
    Function.Injective (Snake.onKer _ _ _ _ (P.compare_j Q k m ρ hm hs hv A B)) :=
  Snake.onKer_injective _ _ _ _ (Q.j_injective k A B) (P.compare_j Q k m ρ hm hs hv A B)

/-- 定理16.25 の蛇の列の第二射。 -/
abbrev snakeSecond := Snake.onSecond _ _ _ _ (P.compare_t Q k m ρ hm hs hv A B)

/-- 定理16.25 の蛇の連結射。 -/
abbrev snakeDelta := Snake.connecting _ _ _ _ _ _ _
    (Q.j_t_exact k A B) (Q.t_surjective k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B)

/-- 定理16.25 の右端の核の任意の元は粗側で持ち上がる。 -/
theorem snake_lift (x : LinearMap.ker (P.pMap Q k m ρ hm hs hv A B)) :
    ∃ y, Q.t k A B y = x.val := Q.t_surjective k A B x.val

/-- 定理16.25 の任意の持ち上げに対し、細側の一意の原像が蛇の連結像を代表する。 -/
theorem snake_representative (x : LinearMap.ker (P.pMap Q k m ρ hm hs hv A B))
    (y : ((Q.part (A ∪ B)).complex k).homology 1) (hy : Q.t k A B y = x.val) :
    ∃! z, P.j k (ρ ⁻¹' A) (ρ ⁻¹' B) z = P.comparisonOne Q k m ρ hm hs hv (A ∪ B) y ∧ P.snakeDelta Q k m ρ hm hs hv A B x = Submodule.Quotient.mk z := by
  obtain ⟨z,hz,hu⟩ := Snake.unique_preimage _ _ _ _ _ (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B))
    (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_t Q k m ρ hm hs hv A B) x y hy
  exact ⟨z,⟨hz,Snake.connecting_eq _ _ _ _ _ _ _ (Q.j_t_exact k A B) (Q.t_surjective k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B)
    x y hy z hz⟩,fun w hw => hu w hw.1⟩

/-- 定理16.25 の大域一次比較の核、p の核、q の余核での完全性。 -/
theorem snake_middle :
    Function.Exact (Snake.onKer _ _ _ _ (P.compare_j Q k m ρ hm hs hv A B)) (P.snakeSecond Q k m ρ hm hs hv A B) ∧
    Function.Exact (P.snakeSecond Q k m ρ hm hs hv A B) (P.snakeDelta Q k m ρ hm hs hv A B) ∧
    Function.Exact (P.snakeDelta Q k m ρ hm hs hv A B) (P.includeQ Q k m ρ hm hs hv A B) :=
  ⟨Snake.exact_second _ _ _ _ _ _ _ (Q.j_t_exact k A B) (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B))
    (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B),
   Snake.exact_connecting _ _ _ _ _ _ _ (Q.j_t_exact k A B) (Q.t_surjective k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B),
   Snake.connecting_exact _ _ _ _ _ _ _ (Q.j_t_exact k A B) (Q.t_surjective k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B)⟩

include ha hb in
/-- 定理16.25 の局所同型の下で蛇の連結射は消える。 -/
theorem snakeDelta_zero : P.snakeDelta Q k m ρ hm hs hv A B = 0 :=
  Snake.connecting_zero _ _ _ _ _ _ _ (Q.j_t_exact k A B) (Q.t_surjective k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B)
    (P.pMap_injective Q k m ρ hm hs hv A B ha hb)

end Area

end SHIGURE.Diagnostic.Gluing
