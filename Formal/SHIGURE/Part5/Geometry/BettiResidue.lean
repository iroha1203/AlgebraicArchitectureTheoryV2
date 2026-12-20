import Formal.SHIGURE.Part5.Geometry.BettiOpen

/-!
# 補題D.4　開近傍と元のスキームでの一次 Betti 数の比較

## Implementation notes

開近傍上の自由複体から得た二つの行列を、茎の同型の逆を通して元のスキームの
局所環に移す。二つの剰余体は型が異なるため、開埋め込みの剰余体同型を通して
ブロック対角行列の階数を比較する。非零小行列式の判定には同型の単射性だけで足りる。
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace SHIGURE.Diagnostic.Betti

/-- 補題D.4 の `value` の比較に使う階数の不変性。有限行列と体準同型は
局所自由表示の剰余体上の行列と開埋め込みの剰余体写像に由来する。 -/
private theorem rank_map_field {K K' : Type*} [Field K] [Field K']
    {I J : Type*} [Fintype I] [Fintype J] (M : Matrix J I K) (φ : K →+* K') :
    (M.map φ).rank = M.rank := by
  refine eq_of_forall_le_iff fun t => ?_
  simp only [le_rank_iff, ← map_minor, map_ne_zero_iff φ φ.injective]

/-- 補題D.4 の `value` と局所表示の評価を結ぶ補題。`f` は点 `f x` の開近傍、
`A` と `B` はその上で基底を選んだ三項の二つの微分を表す。茎と剰余体の同型は
開埋め込みから得られ、合成零は階数の比較には不要。 -/
theorem value_residue {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)
    {l m n : ℕ} (A : Matrix (Fin m) (Fin n) Γ(X, ⊤)) (B : Matrix (Fin l) (Fin m) Γ(X, ⊤)) :
    value ((A.map (X.presheaf.Γgerm x).hom).map (inv (f.stalkMap x)).hom)
      ((B.map (X.presheaf.Γgerm x).hom).map (inv (f.stalkMap x)).hom)
      (Y.residue (f x)).hom = value A B (X.Γevaluation x).hom := by
  have heval : X.presheaf.Γgerm x ≫ inv (f.stalkMap x) ≫ Y.residue (f x) ≫
      f.residueFieldMap x = X.Γevaluation x := by
    rw [Scheme.residue_residueFieldMap, IsIso.inv_hom_id_assoc]
    rfl
  have hmap {a b : ℕ} (M : Matrix (Fin a) (Fin b) Γ(X, ⊤)) :
      ((((M.map (X.presheaf.Γgerm x).hom).map (inv (f.stalkMap x)).hom).map
        (Y.residue (f x)).hom).map (f.residueFieldMap x).hom) = M.map (X.Γevaluation x).hom := by
    ext i j
    exact ConcreteCategory.congr_hom heval (M i j)
  rw [value, value, ← rank_map_field _ (f.residueFieldMap x).hom,
    map_block, map_block, hmap A, hmap B, map_block]

end SHIGURE.Diagnostic.Betti
