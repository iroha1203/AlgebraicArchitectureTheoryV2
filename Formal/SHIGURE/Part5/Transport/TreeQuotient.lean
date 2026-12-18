import Formal.SHIGURE.Part5.Transport.TreeIdeal

/-!
# 構成14.6b　操作イデアルによる商構造

## Implementation notes

本文の商加群には各 sort で mathlib の部分加群による商を使う。原始操作と量で
入力の型が異なるため、有限個の加群を引数に取る一つの多重線形写像について
先に商への降下を示す。代表元の選択に線形性を課すと商射の分裂が必要になる。
そこで一度に一つの位置で代表元を変え、入力の差に対する閉性から出力の類の
一致を示す。空の入力列も有限集合に関する帰納法の基底の場合に含まれる。
-/

open CategoryTheory Function
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R : Type u} [CommRing R]

section Operation

variable {ι : Type u} {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : Type u} [AddCommGroup N] [Module R N]
    (P : ∀ i, Submodule R (M i)) (Q : Submodule R N) (f : MultilinearMap R M N)

/-- 商操作の評価に使う関数。各入力の代表元に元の操作を適用して出力の類を取る。 -/
private def quotientValue (x : ∀ i, M i ⧸ P i) : N ⧸ Q :=
  Q.mkQ (f (fun i => Quotient.out (x i)))

variable [Finite ι] (h : ∀ (x : ∀ i, M i) (i : ι), x i ∈ P i → f x ∈ Q)

include h in
/-- 構成14.6b の一入力に関する閉性から、全ての入力で代表元を変えられる。 -/
private theorem quotient_congr (x y : ∀ i, M i)
    (e : ∀ i, (P i).mkQ (x i) = (P i).mkQ (y i)) :
    Q.mkQ (f x) = Q.mkQ (f y) := by
  classical
  letI := Fintype.ofFinite ι
  have aux (s : Finset ι) : Q.mkQ (f (s.piecewise x y)) = Q.mkQ (f y) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert]
      refine Eq.trans ?_ ih
      symm
      apply (Submodule.Quotient.eq Q).mpr
      rw [f.map_update, sub_sub_cancel]
      apply h _ i
      rw [update_self, s.piecewise_eq_of_notMem _ _ hi]
      exact (Submodule.Quotient.eq (P i)).mp (e i).symm
  simpa only [Finset.piecewise_univ] using aux Finset.univ

include h in
/-- 商操作の線形性を調べる位置だけ指定した代表元で計算する。 -/
private theorem quotientValue_update [DecidableEq ι] (x : ∀ i, M i ⧸ P i) (i : ι) (z : M i) :
    quotientValue P Q f (update x i ((P i).mkQ z)) =
      Q.mkQ (f (update (fun j => Quotient.out (x j)) i z)) := by
  apply quotient_congr P Q f h
  intro j
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_out]
  by_cases e : j = i
  · subst j
    rw [update_self, update_self, Submodule.mkQ_apply]
  · rw [update_of_ne e, update_of_ne e, Submodule.mkQ_apply, Submodule.Quotient.mk_out]

/-- 構成14.6b の閉性の下で商加群の上に誘導される多重線形写像。 -/
private def quotientOperation : MultilinearMap R (fun i => M i ⧸ P i) (N ⧸ Q) where
  toFun := quotientValue P Q f
  map_update_add' x i a b := by
    obtain ⟨a, rfl⟩ := (P i).mkQ_surjective a
    obtain ⟨b, rfl⟩ := (P i).mkQ_surjective b
    rw [← map_add (P i).mkQ, quotientValue_update P Q f h, quotientValue_update P Q f h,
      quotientValue_update P Q f h, f.map_update_add, map_add]
  map_update_smul' x i r a := by
    obtain ⟨a, rfl⟩ := (P i).mkQ_surjective a
    rw [← map_smul (P i).mkQ, quotientValue_update P Q f h, quotientValue_update P Q f h,
      f.map_update_smul, map_smul]

/-- 商射が操作を保つことを、任意の入力の像での計算として与える。 -/
private theorem quotientOperation_apply (x : ∀ i, M i) :
    quotientOperation P Q f h (fun i => (P i).mkQ (x i)) = Q.mkQ (f x) := by
  apply quotient_congr P Q f h
  intro i
  exact Submodule.Quotient.mk_out ((P i).mkQ (x i))

end Operation

variable {σ : Signature.{u}} {A : TensorStructure R σ} {J : Family A} (c : Closed A J)

/-- 構成14.6b の操作イデアルによる各 sort の商に、原始操作と量を誘導する。 -/
def quotient : TensorStructure R σ where
  carrier s := ModuleCat.of R (A.carrier s ⧸ J s)
  total f := quotientOperation (fun i : TensorPosition (σ.totalArity f).inputs => J i.1)
    (J (σ.totalArity f).output) (A.total f) (c.total f)
  quantity q := quotientOperation (fun i : TensorPosition (σ.quantityArity q).inputs => J i.1)
    (J (σ.quantityArity q).output) (A.quantity q) (c.quantity q)

/-- 構成14.6b の商への標準射。各成分は部分加群による商射である。 -/
def project : A ⟶ quotient c where
  onSort s := (J s).mkQ
  preservesTotal f x := (quotientOperation_apply
    (fun i : TensorPosition (σ.totalArity f).inputs => J i.1)
    (J (σ.totalArity f).output) (A.total f) (c.total f) x).symm
  preservesQuantity q x := (quotientOperation_apply
    (fun i : TensorPosition (σ.quantityArity q).inputs => J i.1)
    (J (σ.quantityArity q).output) (A.quantity q) (c.quantity q) x).symm

/-- 標準射は各担体で部分加群の剰余類を取る。 -/
theorem project_apply (s : σ.SortType) (x : A.carrier s) :
    (project c).onSort s x = (J s).mkQ x := rfl

/-- 商上の Law の検証で各入力を元の担体へ持ち上げるための全射性。 -/
theorem project_surjective (s : σ.SortType) : Surjective ((project c).onSort s) :=
  (J s).mkQ_surjective

end SHIGURE.Transport.Multilinear
