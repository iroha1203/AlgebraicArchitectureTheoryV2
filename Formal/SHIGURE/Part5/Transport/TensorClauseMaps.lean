import Formal.SHIGURE.Part5.Transport.TensorGraph

/-!
# 定理14.2　テンソル式と指定部分加群の射による保存

## Implementation notes

入力の添字を翻訳前の出現位置に保ち、第7章の並べ替えとの可換性を純テンソルで示す。
グラフは第4章の定義域の因子化により部分加群全体を送る。像の証人も同じ射で送れば
よいので、射の可逆性や部分加群への所属の反映は仮定しない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure

variable {k : Type u} [CommRing k] {S T : Signature.{u}} {A B : Diagrams k T}
  {σ : S.SortType → T.SortType} {X Y : Space S T}

/-- 設定14.1 の構造保存射が、入力、テンソル式の型、グラフの座標に誘導する線形写像。 -/
def Space.map (σ : S.SortType → T.SortType) (f : A ⟶ B) :
    (X : Space S T) → (X.module σ A →ₗ[k] X.module σ B)
  | .inputs Γ => PiTensorProduct.map (fun j : TensorPosition Γ => (forgetHom f).onSort (σ j.1))
  | .shape X => X.mapSorts (forgetHom f).onSort
  | .pair X Y => (X.map σ f).prodMap (Y.map σ f)

/-- 入力の並べ替えと射の可換性。同じ sort の異なる出現もそれぞれの位置で比較する。 -/
private theorem rename_natural (σ : S.SortType → T.SortType) (f : A ⟶ B)
    (Γ : List S.SortType) :
    ((Space.shape (.arguments (Γ.map σ)) : Space S T).map σ f).comp
        (renamedArgumentsEquiv (S := S) A.toTensorStructure σ Γ).toLinearMap =
      (renamedArgumentsEquiv (S := S) B.toTensorStructure σ Γ).toLinearMap.comp
        ((Space.inputs Γ : Space S T).map σ f) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  let g := forgetHom f
  change PiTensorProduct.map (fun j : TensorPosition (Γ.map σ) => g.onSort j.1)
      (renamedArgumentsEquiv A.toTensorStructure σ Γ (PiTensorProduct.tprod k x)) =
    renamedArgumentsEquiv B.toTensorStructure σ Γ
      (PiTensorProduct.map (fun j : TensorPosition Γ => g.onSort (σ j.1))
        (PiTensorProduct.tprod k x))
  simp only [PiTensorProduct.map_tprod, renamedArgumentsEquiv_tprod]
  apply congrArg (PiTensorProduct.tprod k)
  funext j
  obtain ⟨l, rfl⟩ := (TensorPosition.mapEquiv σ Γ).surjective j
  rw [TensorPosition.mapEquiv_apply, renameArguments_mapSorts, renameArguments_mapSorts]

/-- 定理14.2 の射に関する自然性。翻訳に使う全ての線形項の評価と可換になる。 -/
theorem Term.eval_natural (t : Term k σ X Y) (f : A ⟶ B) :
    ∀ x : X.module σ A, Y.map σ f (t.eval A x) = t.eval B (X.map σ f x) := by
  induction t with
  | rename Γ => exact LinearMap.congr_fun (rename_natural (S := S) σ f Γ)
  | expr e => exact LinearMap.congr_fun (e.eval_natural (forgetHom f))
  | fst | snd => intro x; rfl
  | pair a b ha hb => intro x; exact Prod.ext (ha x) (hb x)
  | comp b a hb ha =>
    intro x
    exact (hb (a.eval A x)).trans (congrArg (b.eval B) (ha x))
  | add a b ha hb =>
    intro x
    simp only [Term.eval, LinearMap.add_apply, map_add, ha, hb]
  | smul r a ha =>
    intro x
    simp only [Term.eval, LinearMap.smul_apply, map_smul, ha]

/-- 定理14.2 の制約保存。原始グラフの入出力を同じ因子化で送り、像では証人を送る。 -/
theorem Constraint.map_mem (p : Constraint k σ X) (f : A ⟶ B) :
    ∀ {x : X.module σ A}, x ∈ p.eval A → X.map σ f x ∈ p.eval B := by
  induction p with
  | rel r =>
    intro x hx
    exact (readLinearArrow f).relation r ⟨x,hx⟩
  | graph p =>
    rintro _ ⟨z,rfl⟩
    obtain ⟨g, hg, hv⟩ := dom_factor f p
    exact ⟨g z, Prod.ext (LinearMap.congr_fun hg z) (LinearMap.congr_fun hv z)⟩
  | @tensor X Y Z W p q hp hq =>
    let L : Space S T := .pair (.shape (.tensor X Z)) (.shape (.tensor Y W))
    change (p.tensor q).eval A ≤ ((p.tensor q).eval B).comap (L.map σ f)
    rw [eval, Submodule.map₂_le]
    intro x hx y hy
    exact Submodule.apply_mem_map₂ tensorPairs (hp hx) (hq hy)
  | ker t =>
    intro x hx
    change t.eval A x = 0 at hx
    apply LinearMap.mem_ker.mpr
    rw [← t.eval_natural f x, hx, map_zero]
  | both p q hp hq =>
    intro x hx
    exact ⟨hp hx.1, hq hx.2⟩
  | image t p hp =>
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, hp hx, (t.eval_natural f x).symm⟩
  | preimage t p hp =>
    intro x hx
    change t.eval B _ ∈ p.eval B
    rw [← t.eval_natural f x]
    exact hp hx

end SHIGURE.Transport.TensorClause
