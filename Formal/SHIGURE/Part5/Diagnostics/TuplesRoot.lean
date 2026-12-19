import Formal.SHIGURE.Part5.Diagnostics.Tuples
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 補題16.26　明示的な根による一次消滅

## Implementation notes

頂点を引数にしてから根を選ぶ。空集合に根を与える必要がなく、同じ Source では非空性の証明によらず同じ根を使える。各成分で線形なので直和にも有限台を保って作用する。
-/

open CategoryTheory
open scoped DirectSum
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.SourceTuples
variable {S : Type u} (V : S → Type v) [∀ s, Finite (V s)]
  (Λ : Type w) [CommRing Λ]

/-- 補題16.26 の根。頂点がある成分でだけ選ぶ。 -/
def root {X : Type*} (x : X) : X := Classical.choice (show Nonempty X from ⟨x⟩)

/-- 補題16.26 の根は同じ成分の任意の二頂点で等しい。 -/
theorem root_eq {X : Type*} (x y : X) : root x = root y := rfl

/-- 補題16.26 の原始元を与える次数を下げる線形写像。 -/
def primitive : Edges V Λ →ₗ[Λ] Vertices V Λ :=
  DirectSum.lmap fun s =>
    (show (V s × V s → Λ) →ₗ[Λ] (V s → Λ) from
      { toFun := fun z x => z (root x,x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

omit [∀ s, Finite (V s)] in
/-- 補題16.26 の根からの明示式。 -/
theorem primitive_apply (z : Edges V Λ) (s : S) (v : V s) :
    primitive V Λ z s v = z s (root v,v) := by
  rw [primitive,DirectSum.lmap_apply]
  rfl

/-- 補題16.26 の閉元は根からの原始元の微分。反復を許す三つ組を使う。 -/
theorem d₀_primitive (z : Edges V Λ) (hz : d₁ V Λ z = 0) :
    d₀ V Λ (primitive V Λ z) = z := by
  apply DirectSum.ext
  intro s
  funext e
  obtain ⟨x,y⟩ := e
  have h : d₁ V Λ z s (root x,x,y) = 0 := by rw [hz]; rfl
  rw [d₁_apply] at h
  rw [d₀_apply,primitive_apply,primitive_apply,root_eq y x]
  rw [← neg_sub (z s (root x,x)) (z s (root x,y))]
  exact (neg_eq_iff_add_eq_zero.mpr h)

/-- 補題16.26 の任意可換環での一次消滅。Source の総数に有限性を課さない。 -/
theorem h_one_zero (x : (complex V Λ).homology 1) : x = 0 := by
  obtain ⟨z,rfl⟩ := classOf_surjective _ _ x
  apply (classOf_eq_zero_iff _ _ _).mpr
  refine ⟨primitive V Λ z.val,?_⟩
  have hz := z.property
  change ((complex V Λ).d 1 2).hom z.val = 0 at hz
  rw [complex_d_one] at hz
  change ((complex V Λ).d 0 1).hom (primitive V Λ z.val) = z.val
  rw [complex_d_zero]
  exact d₀_primitive V Λ z.val hz

end SHIGURE.Diagnostic.SourceTuples
