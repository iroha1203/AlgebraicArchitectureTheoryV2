import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Two

/-!
# 定理20.14　零次比較の相違

## Implementation notes

命題16.2 の頂点公式から定数関数の引き戻しを求める。n = 2 では実際の
誘導射が閉路側で恒等、道側で対角写像となる。係数体の標数によらず
二座標のうち一つだけが非零の組を使って全射性の相違を示す。
-/

namespace SHIGURE.LawSupport

open Diagnostic HomologicalComplex
universe u s v w r
noncomputable section

/-- 定理20.14 で使用する命題16.2 の零次の比較は定数関数の類を保つ。 -/
theorem Primitive.u_constant {S : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
    (P : Primitive S T U K M) (Λ : Type r) [Field Λ] (A : Set U) (c : Λ) :
    homologyMap (P.u Λ A) 0 (vertexClass _ Λ (constantVertex _ Λ c)) =
      vertexClass _ Λ (constantVertex _ Λ c) := by
  rw [vertexClass_apply, vertexClass_apply, homologyMap_classOf]
  apply congrArg (classOf _ 0)
  apply Subtype.ext
  rw [mapCocycle_val]
  funext i
  exact CellMap.shortMap_τ₁_apply _ Λ (P.compatible.visibleMap P.left_mono P.right_mono P.maps
    (Set.mapsTo_preimage P.ρ A)) (fun _ => c) i

namespace Cycle
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 定理20.14 の第一領域の粗い側の可視な一点。 -/
def leftPoint : (coarse (leftSet k)).V := ⟨(), 0, Set.mem_univ _, rfl⟩

/-- 定理20.14 の第一領域で粗い側の H⁰ は一次元。 -/
def pointZero : Λ ≃ₗ[Λ] ((coarse (leftSet k)).cochains Λ).homology 0 :=
  connectedClass _ Λ (leftPoint k) fun x _ p =>
    congrArg x (Subtype.ext (@Subsingleton.elim Unit _ p.val _))

/-- 定理20.14 の閉路側の零次比較は上記の座標で恒等。 -/
theorem zero_cycle (c : Λ) :
    homologyMap ((system k true).u Λ (leftSet k)) 0 (pointZero k Λ c) =
      cycleZero k Λ c :=
  (system k true).u_constant Λ (leftSet k) c

/-- 定理20.14 の道側の零次比較は上記の座標で対角。 -/
theorem zero_path (c : Λ) :
    pathZero k Λ (homologyMap ((system k false).u Λ (leftSet k)) 0 (pointZero k Λ c)) =
      (c, c) := by
  change pathZero k Λ (homologyMap ((system k false).u Λ (leftSet k)) 0
    (vertexClass _ Λ (constantVertex _ Λ c))) = _
  rw [Primitive.u_constant]
  unfold pathZero
  erw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- 定理20.14 の n = 2, A = {0} での相違。閉路側の零次比較は全単射、道側は全射でない。 -/
theorem zero_differs :
    size 0 = 2 ∧
    Function.Bijective (homologyMap ((system 0 true).u Λ (leftSet 0)) 0).hom ∧
    ¬ Function.Surjective (homologyMap ((system 0 false).u Λ (leftSet 0)) 0).hom := by
  refine ⟨size_zero, ?_, ?_⟩
  · apply (Function.Bijective.of_comp_iff _ (pointZero 0 Λ).bijective).mp
    have e : (homologyMap ((system 0 true).u Λ (leftSet 0)) 0).hom ∘ pointZero 0 Λ =
        ⇑(cycleZero 0 Λ) := funext (zero_cycle 0 Λ)
    rw [e]
    exact (cycleZero 0 Λ).bijective
  · intro hs
    obtain ⟨x, hx⟩ := ((pathZero 0 Λ).surjective.comp hs) (0, 1)
    obtain ⟨c, rfl⟩ := (pointZero 0 Λ).surjective x
    have h : (c, c) = (0, 1) := (zero_path 0 Λ c).symm.trans hx
    exact zero_ne_one ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))

end Cycle
end
end SHIGURE.LawSupport
