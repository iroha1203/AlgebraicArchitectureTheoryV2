import Formal.SHIGURE.Part5.Transport.ConstraintTensorRawMatches

/-!
# 構成14.10c　全生比較上の係数変更と宣言制限

## Implementation notes

構造比較の関手には支持付きの代表を用いる。逆元欄を含む比較に対しては定義8.1 の
各環内の指定を使う。いずれも同じ成分の等式から比較を含めた関手の等式を得る。
-/

open CategoryTheory

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

open Restriction (Plan smaller)
open Intertwining

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] {D : Input k}

variable [Algebra k R] [Algebra k S] (C : Plan D)

/-- 構造の保存を両方向で検査した全比較についての設定14.9(4)。 -/
theorem all_square (h : Coherent (Reduct.original C) R) (g : Coherent (Reduct.selected C) R)
    (h' : Coherent (Reduct.original C) S) (g' : Coherent (Reduct.selected C) S) (b : R →ₐ[k] S) :
    letI := allGroupoid (coherent h)
    letI := allGroupoid (coherent g)
    letI := allGroupoid (coherent h')
    letI := allGroupoid (coherent g')
    restrictAll C h g ⋙ allFunctor (coherent g) (coherent g') b =
      allFunctor (coherent h) (coherent h') b ⋙ restrictAll C h' g' := by
  letI := allGroupoid (coherent h)
  letI := allGroupoid (coherent g)
  letI := allGroupoid (coherent h')
  letI := allGroupoid (coherent g')
  refine Functor.hext (fun x => (rawSelect_change C b x).symm) ?_
  intro x y f
  apply Reduct.comparison_heq (P := Matches (terms (smaller C) (Reduct.selected C)))
    (rawSelect_change C b x).symm (rawSelect_change C b y).symm
  exact heq_of_eq (labelSelect_map C b.toRingHom f.val).symm

/-- 添字の等式を介した行列の一致を係数変更で移す。 -/
private theorem map_heq {i j i' j' : D.Index} (b : R →ₐ[k] S)
    (e : i = i') (d : j = j') {f : Label D R i j} {g : Label D R i' j'} (h : HEq f g) :
    HEq (f.map b.toRingHom) (g.map b.toRingHom) := by
  subst i' j'
  exact heq_of_eq (congrArg (Label.map b.toRingHom) (eq_of_heq h))

/-- 設定14.9(4) の逆元欄を含む生比較。各環で指定された制限が保持座標と比較行列を
取り出すことから、係数変更との可換性が関手の等式として従う。 -/
theorem specified_square {t : Terms (input D)} {u : Terms (input (smaller C))}
    (h : Coherent t R) (g : Coherent u R) (h' : Coherent t S) (g' : Coherent u S)
    (b : R →ₐ[k] S) :
    letI := rawGroupoid (input D) t h
    letI := rawGroupoid (input (smaller C)) u g
    letI := rawGroupoid (input D) t h'
    letI := rawGroupoid (input (smaller C)) u g'
    ∀ (L : Raw (input D) R ⥤ Raw (input (smaller C)) R)
      (M : Raw (input D) S ⥤ Raw (input (smaller C)) S),
      (∀ x, L.obj x = rawSelect C x) →
      (∀ x, M.obj x = rawSelect C x) →
      (∀ {x y} (f : x ⟶ y), HEq (L.map f).val (labelSelect C f.val)) →
      (∀ {x y} (f : x ⟶ y), HEq (M.map f).val (labelSelect C f.val)) →
      L ⋙ rawFunctor (input (smaller C)) u g g' b = rawFunctor (input D) t h h' b ⋙ M := by
  letI := rawGroupoid (input D) t h
  letI := rawGroupoid (input (smaller C)) u g
  letI := rawGroupoid (input D) t h'
  letI := rawGroupoid (input (smaller C)) u g'
  intro L M l m p q
  have obj (x : Raw (input D) R) :
      rawMap (input (smaller C)) b (L.obj x) = M.obj (rawMap (input D) b x) := by
    rw [l,m,rawSelect_change]
  refine Functor.hext obj ?_
  intro x y f
  apply Reduct.comparison_heq (P := Corresponds u) (obj x) (obj y)
  exact (map_heq b (congrArg Raw.index (l x)) (congrArg Raw.index (l y)) (p f)).trans
    ((heq_of_eq (labelSelect_map C b.toRingHom f.val).symm).trans
      (q ((rawFunctor (input D) t h h' b).map f)).symm)

end SHIGURE.Transport.Constraint.Tensor
