import Formal.SHIGURE.Part5.Transport.ConstraintInput

/-!
# 構成14.10c　比較行列の引き戻しと係数変更

## Implementation notes

定義8.5 の各翻訳に対し、共通の図式形の頂点ごとに指定階数の一般線形群を取る。
組立条件を検査する前の比較にも使えるように、解の間の射を介さず、
元の翻訳のソート写像と階数の等式から第8章の `reindex` を構成する。
行列と逆行列を別々に移すと両方向の積を再検査する必要があるため、
係数変更には一般線形群上の準同型 `PolynomialBasisFamily.mapRing` を使う。
-/

open CategoryTheory SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedBasisReindex

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]

/-- 構成14.10c の比較に使う、指定された翻訳での全頂点・全ソートの基底変換。 -/
abbrev Basis (D : Input k) (R : Type u) [CommRing R] (i : D.Index) :=
  (v : D.shape.Vertex) → PolynomialBasisFamily R (rankAtShape (D.spec i) D.shape (D.same i) v)

variable (D : Input k)

/-- 定義8.5 の翻訳同型が保つ階数を用いて、後続の比較行列を手前の頂点表示に移す。 -/
def pullBasis {i j : D.Index} (f : i ⟶ j) (g : Basis D R j) : Basis D R i :=
  fun v => reindex (Theory.sortMap (D.original.theory.map f v).hom)
    (D.original.rank_map f v) (g v)

/-- `pullBasis_id` 用に、ソート写像が恒等なら指定階数の移送も恒等となることを示す。 -/
private theorem reindex_of_id {σ : Type u} {m : σ → ℕ} {f : σ → σ}
    (hf : f = id) (same : ∀ s, m (f s) = m s) (g : PolynomialBasisFamily R m) :
    reindex f same g = g := by
  subst f
  rfl

/-- `pullBasis` の恒等則。元の理論の恒等射が各ソートを保つことを使う。 -/
theorem pullBasis_id {i : D.Index} (g : Basis D R i) :
    pullBasis D (𝟙 i) g = g := by
  funext v
  have e : Theory.sortMap (D.original.theory.map (𝟙 i) v).hom = id := by
    rw [D.original.theory.map_id, ObjectProperty.FullSubcategory.id_hom, Theory.sortMap_id]
  exact reindex_of_id e (D.original.rank_map (𝟙 i) v) (g v)

/-- `pullBasis_comp` 用に、二つの階数対応から合成時の行列の移送を計算する。 -/
private theorem reindex_of_comp {σ τ υ : Type u} {m : σ → ℕ} {n : τ → ℕ} {p : υ → ℕ}
    {f : σ → τ} {h : τ → υ} {q : σ → υ} (e : q = h ∘ f)
    (hf : ∀ s, n (f s) = m s) (hh : ∀ t, p (h t) = n t)
    (hq : ∀ s, p (q s) = m s) (g : PolynomialBasisFamily R p) :
    reindex q hq g = reindex f hf (reindex h hh g) := by
  subst q
  have em : n ∘ f = m := funext hf
  subst m
  have en : p ∘ h = n := funext hh
  subst n
  rfl

/-- `pullBasis` の合成則。翻訳の合成を元のソート写像の合成に移して適用順を得る。 -/
theorem pullBasis_comp {i j l : D.Index} (f : i ⟶ j) (h : j ⟶ l) (g : Basis D R l) :
    pullBasis D (f ≫ h) g = pullBasis D f (pullBasis D h g) := by
  funext v
  have e : Theory.sortMap (D.original.theory.map (f ≫ h) v).hom =
      Theory.sortMap (D.original.theory.map h v).hom ∘
        Theory.sortMap (D.original.theory.map f v).hom := by
    rw [D.original.theory.map_comp, ObjectProperty.FullSubcategory.comp_hom, Theory.sortMap_comp]
  exact reindex_of_comp e (D.original.rank_map f v) (D.original.rank_map h v)
    (D.original.rank_map (f ≫ h) v) (g v)

/-- `pullBasis` は指定階数の各一般線形群で比較行列の積を保つ。 -/
theorem pullBasis_mul {i j : D.Index} (f : i ⟶ j) (g l : Basis D R j) :
    pullBasis D f (g * l) = pullBasis D f g * pullBasis D f l := by
  funext v
  exact reindex_mul (Theory.sortMap (D.original.theory.map f v).hom)
    (D.original.rank_map f v) (g v) (l v)

/-- `pullBasis` は翻訳の階数対応に沿って全頂点の単位行列を保つ。 -/
theorem pullBasis_one {i j : D.Index} (f : i ⟶ j) :
    pullBasis D f (1 : Basis D R j) = 1 := by
  funext v
  exact reindex_one (R := R) (Theory.sortMap (D.original.theory.map f v).hom)
    (D.original.rank_map f v)

/-- 構成14.10c の環射を比較行列とその逆行列の各成分に作用させる。 -/
def mapBasis (b : R →+* S) {i : D.Index} (g : Basis D R i) : Basis D S i :=
  fun v => PolynomialBasisFamily.mapRing b (g v)

/-- `mapBasis` は任意の係数環射に対して恒等比較の単位行列を保つ。 -/
theorem mapBasis_one (b : R →+* S) {i : D.Index} :
    mapBasis D b (1 : Basis D R i) = 1 := by
  funext v
  exact map_one (PolynomialBasisFamily.mapRing (m := rankAtShape (D.spec i) D.shape (D.same i) v) b)

/-- `mapBasis` は各頂点で係数環射が誘導する準同型により行列積を保つ。 -/
theorem mapBasis_mul (b : R →+* S) {i : D.Index} (g l : Basis D R i) :
    mapBasis D b (g * l) = mapBasis D b g * mapBasis D b l := by
  funext v
  exact map_mul (PolynomialBasisFamily.mapRing b) (g v) (l v)

/-- `mapBasis_pull` 用に、階数の等式による移送と係数環射の可換性を示す。 -/
private theorem mapRing_reindex (b : R →+* S) {σ τ : Type u} {m : σ → ℕ} {n : τ → ℕ}
    (f : σ → τ) (same : ∀ s, n (f s) = m s) (g : PolynomialBasisFamily R n) :
    PolynomialBasisFamily.mapRing b (reindex f same g) =
      reindex f same (PolynomialBasisFamily.mapRing b g) := by
  have em : n ∘ f = m := funext same
  subst m
  rfl

/-- 構成14.10c の比較の合成に使う補題。翻訳の階数対応は係数環に依存せず、
`mapBasis` は `pullBasis` と可換である。 -/
theorem mapBasis_pull (b : R →+* S) {i j : D.Index} (f : i ⟶ j) (g : Basis D R j) :
    mapBasis D b (pullBasis D f g) = pullBasis D f (mapBasis D b g) := by
  funext v
  exact mapRing_reindex b (Theory.sortMap (D.original.theory.map f v).hom)
    (D.original.rank_map f v) (g v)

end SHIGURE.Transport.Constraint
