import Formal.SHIGURE.Part5.Transport.TreeFree

/-!
# 構成14.6b　商への入力の持ち上げと目標 Law

## Implementation notes

目標 Law の入力にはテンソル積の任意の元が現れる。引数列では純テンソルの各成分を
持ち上げ、スカラー倍と和に関する帰納法で全射性を示す。これにより商射の線形な
切断を仮定せずに済む。出力にも一般のテンソル形を許すため、関係元の消滅を
出力の形に沿う写像で両辺が一致することとして扱い、式の評価の自然性を適用する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {A B : TensorStructure R σ}

/-- 構成14.6b の商射は各 sort で全射なので、任意の入力形についても
原像を取れる。これは入力が空の場合も含む `TensorShape.mapSorts` の補題。 -/
theorem mapSorts_surjective (f : A ⟶ B) (surj : ∀ s, Function.Surjective (f.onSort s))
    (X : TensorShape σ.SortType) : Function.Surjective (X.mapSorts f.onSort) := by
  induction X with
  | unit => exact fun x => ⟨x, rfl⟩
  | sort s => exact surj s
  | arguments Γ =>
    change Function.Surjective (PiTensorProduct.map (fun i : TensorPosition Γ => f.onSort i.1))
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      choose y hy using fun i : TensorPosition Γ => surj i.1 (x i)
      refine ⟨r • PiTensorProduct.tprod R y, ?_⟩
      rw [map_smul, PiTensorProduct.map_tprod, funext hy]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  | tensor X Y hx hy => exact TensorProduct.map_surjective hx hy

/-- 構成14.6b の第一種の関係を商射で零に送ると、自由代数の全入力で両辺の像が
一致する。この条件と各 sort での全射性から商での `TensorLaw.holds` を得る。 -/
theorem holds_of_surjective (f : A ⟶ B) (surj : ∀ s, Function.Surjective (f.onSort s))
    (l : TensorLaw R σ)
    (h : ∀ x, l.target.mapSorts f.onSort (l.left.eval A x) =
      l.target.mapSorts f.onSort (l.right.eval A x)) : l.holds B := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := mapSorts_surjective f surj l.source y
  calc
    _ = l.target.mapSorts f.onSort (l.left.eval A x) :=
      (LinearMap.congr_fun (l.left.eval_natural f) x).symm
    _ = l.target.mapSorts f.onSort (l.right.eval A x) := h x
    _ = _ := LinearMap.congr_fun (l.right.eval_natural f) x

end SHIGURE.Transport.Multilinear
