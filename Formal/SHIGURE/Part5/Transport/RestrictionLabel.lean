import Formal.SHIGURE.Part5.Transport.RestrictionCandidate
import Formal.SHIGURE.Part5.Transport.IntertwiningRecovery

/-!
# 構成14.10c　全比較ラベルの宣言制限

## Implementation notes

設定14.9(4) は許容性を課す前の比較にも適用する。第8章の宣言制限が与える
sort の写像と指定階数の等式で、逆行列を含む一般線形群を引き戻す。
モデルの存在を仮定せずに作用を比較するため、各頂点で指定階数の全ベクトルを使う。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedBasisReindex
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Restriction

open Intertwining

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
variable {D : Input k} (C : Plan D) {i j l : D.Index}

/-- 第8章の共通の図式形で、制限後の sort に元の名前を対応させる。 -/
def sortForget (i : D.Index) (v : D.shape.Vertex) :
    (theory (smaller C) i v).obj.signature.SortType → (theory D i v).obj.signature.SortType :=
  let A := C.atIndex i
  contextSortForget (D.spec i) A.names A.trees A.closed A.sorts A.totals A.quantities
    A.extra A.units D.shape (D.same i) v

/-- 残す sort の指定階数は元の指定階数であり、係数環によらない。 -/
theorem rank_sortForget (i : D.Index) (v : D.shape.Vertex) :
    ∀ s, rank D i v (sortForget C i v s) = rank (smaller C) i v s :=
  let A := C.atIndex i
  congrFun (contextRankAtShape (D.spec i) A.names A.trees A.closed A.sorts A.totals
    A.quantities A.extra A.units D.shape (D.same i) v).symm

/-- 設定14.9(4) の宣言制限。翻訳を保ち、残る sort の可逆行列を取り出す。 -/
def labelSelect (f : Label D R i j) : Label (smaller C) R i j :=
  ⟨f.arrow,fun v => reindex (sortForget C i v) (rank_sortForget C i v) (f.basis v)⟩

/-- `labelSelect` の作用を第8章の同じ全ベクトルで読むための写像。 -/
def pointForget (i : D.Index) (v : D.shape.Vertex) (K : Type u) :
    Point (smaller C) i v K → Point D i v K :=
  let A := C.atIndex i
  contextRankPointsForget (D.spec i) A.names A.trees A.closed A.sorts A.totals A.quantities
    A.extra A.units D.shape (D.same i) K v

/-- 元の sort とベクトルから制限後の点を一意に復元できる。 -/
theorem pointForget_injective (i : D.Index) (v : D.shape.Vertex) (K : Type u) :
    Function.Injective (pointForget C i v K) := by
  let A := C.atIndex i
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  have e : s = t := contextSortForget_injective (D.spec i) A.names A.trees A.closed A.sorts
    A.totals A.quantities A.extra A.units D.shape (D.same i) v (congrArg Sigma.fst h)
  subst t
  apply congrArg (Sigma.mk s)
  exact (cast_bijective (congrArg (fun n => Fin n → K) (rank_sortForget C i v s).symm)).injective
    (eq_of_heq (Sigma.mk.inj h).2)

/-- `pointForget` はベクトルの座標を変えず、単位行列による作用となる。 -/
private theorem pointForget_basisPoints (i : D.Index) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    pointForget C i v K =
      basisPoints (sortForget C i v) (rank_sortForget C i v)
        (1 : PolynomialBasisFamily R (rank (smaller C) i v)) K := by
  funext ⟨s,x⟩
  change pointForget C i v K ⟨s,x⟩ = ⟨sortForget C i v s, cast
    (congrArg (fun n => Fin n → K) (rank_sortForget C i v s).symm)
    ((1 : PolynomialBasisFamily R (rank (smaller C) i v)).natural.app K s x)⟩
  rw [PolynomialBasisFamily.natural_one]
  rfl

/-- `act_labelSelect` 用に、sort の可換図式を全ベクトルの可換図式に移す。 -/
private theorem basisPoints_square {σ τ σ' τ' : Type u}
    {m : σ → ℕ} {n : τ → ℕ} {m' : σ' → ℕ} {n' : τ' → ℕ}
    (s : σ' → σ) (t : τ' → τ) (f : σ → τ) (g : σ' → τ')
    (hs : ∀ a, m (s a) = m' a) (ht : ∀ a, n (t a) = n' a)
    (hf : ∀ a, n (f a) = m a) (hg : ∀ a, n' (g a) = m' a)
    (e : t ∘ g = f ∘ s) (G : PolynomialBasisFamily R m)
    (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints t ht (1 : PolynomialBasisFamily R n') K ∘
        basisPoints g hg (reindex s hs G) K =
      basisPoints f hf G K ∘ basisPoints s hs (1 : PolynomialBasisFamily R m') K := by
  rw [← basisPoints_comp, ← basisPoints_comp, reindex_one, one_mul, mul_one]
  exact basisPoints_congr_sort e _ _ _ K

/-- 構成14.10c の制限した行列の作用は、元の行列を同じ全ベクトルに作用させた結果と一致する。 -/
theorem act_labelSelect (f : Label D R i j) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] (p : Point (smaller C) i v K) :
    pointForget C j v K (act (labelSelect C f) v K p) = act f v K (pointForget C i v K p) := by
  rw [pointForget_basisPoints (R := R), pointForget_basisPoints (R := R)]
  refine congrFun (basisPoints_square (sortForget C i v) (sortForget C j v)
    (Theory.sortMap (D.original.theory.map f.arrow v).hom)
    (Theory.sortMap ((smaller C).original.theory.map f.arrow v).hom)
    (rank_sortForget C i v) (rank_sortForget C j v)
    (D.original.rank_map f.arrow v) ((smaller C).original.rank_map f.arrow v) ?_ (f.basis v) K) p
  exact funext (indexedContextSortMapForget D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support f.arrow v)

/-- 設定14.9(4) の可換式。任意の環射に沿う係数変更と全比較の宣言制限は交換する。 -/
theorem labelSelect_map (b : R →+* S) (f : Label D R i j) :
    labelSelect C (f.map b) = (labelSelect C f).map b := by
  refine act_ext rfl ?_
  intro v K _ _
  funext p
  apply pointForget_injective C j v K
  rw [act_labelSelect, act_map, act_map]
  letI : Algebra R K := Algebra.compHom K b
  exact (act_labelSelect C f v K p).symm

/-- `labelSelect` は各頂点の恒等比較を保つ。 -/
theorem labelSelect_identity (i : D.Index) :
    labelSelect C (Label.identity D R i) = Label.identity (smaller C) R i := by
  apply Label.ext
  · rfl
  exact funext fun v => reindex_one (sortForget C i v) (rank_sortForget C i v)

/-- `labelSelect` は翻訳が異なる二つの比較の積を保つ。 -/
theorem labelSelect_trans (f : Label D R i j) (g : Label D R j l) :
    labelSelect C (f.trans g) = (labelSelect C f).trans (labelSelect C g) := by
  refine act_ext rfl ?_
  intro v K _ _
  funext p
  apply pointForget_injective C l v K
  rw [act_labelSelect, act_trans, act_trans, Function.comp_apply, Function.comp_apply,
    act_labelSelect, act_labelSelect]

/-- `labelSelect` は翻訳の逆と全比較行列の逆を同時に保つ。 -/
theorem labelSelect_symm (f : Label D R i j) :
    labelSelect C f.symm = (labelSelect C f).symm := by
  have e := labelSelect_trans C f f.symm
  rw [Label.trans_symm, labelSelect_identity] at e
  calc
    labelSelect C f.symm =
        ((labelSelect C f).symm.trans (labelSelect C f)).trans (labelSelect C f.symm) := by
      rw [Label.symm_trans, Label.identity_trans]
    _ = (labelSelect C f).symm := by rw [Label.trans_assoc, ← e, Label.trans_identity]

end SHIGURE.Transport.Constraint.Restriction
