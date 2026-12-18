import Formal.SHIGURE.Part5.Transport.SetFree

/-!
# 構成14.6b　集合値の自由構造の評価と一意性

## Implementation notes

集合値の場合、木そのものが自由構造の元なので、木の再帰的な評価を直接
各 sort の写像に使う。子の値を第1章の `Assignment` にまとめると、
入力位置を別途列挙せずに全域操作と量を適用でき、定数も空の組で扱える。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial]
variable {G : σ.SortType → Type u}
variable (A : Structure σ) (v : ∀ s, G s → A.carrier s)

/-- 構成14.6b の生成元の像を葉に置き、各節を目標構造の操作で評価する。 -/
private def value (s : σ.SortType) (t : Word σ G s) : A.carrier s :=
  Word.rec (motive := fun s _ => A.carrier s)
    (fun {s} x => v s x)
    (fun f _ ih => A.total f ⟨fun i => ih i⟩)
    (fun q _ ih => A.quantity q ⟨fun i => ih i⟩) t

/-- 構成14.6b の等式理論では関係と部分操作がないため、木の評価は
任意の生成元の割当てから第1章の構造射を与える。 -/
def evaluate : free (σ := σ) G ⟶ A where
  onSort := value A v
  total_comm _ _ := rfl
  quantity_comm _ _ := rfl
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- 構成14.6b で `evaluate` を生成元に制限すると指定した割当てが戻る。 -/
theorem evaluate_generator (s : σ.SortType) (x : G s) :
    (evaluate A v).onSort s (generator (σ := σ) (G := G) x) = v s x :=
  rfl

/-- 構成14.6b の延長の一意性。`free` からの構造射の一致は生成元上で判定できる。 -/
theorem free_ext {A : Structure σ} {h k : free (σ := σ) G ⟶ A}
    (e : ∀ s (x : G s), h.onSort s (generator (σ := σ) (G := G) x) =
      k.onSort s (generator (σ := σ) (G := G) x)) : h = k := by
  apply StructureMap.ext
  change ∀ s (x : Word σ G s), h.onSort s x = k.onSort s x
  intro s x
  induction x with
  | leaf x => exact e _ x
  | total f t ih =>
    let a : Assignment (Word σ G) (σ.totalArity f).inputs := ⟨t⟩
    have same : a.map h.onSort = a.map k.onSort := Assignment.ext (fun i => ih i)
    exact (h.total_comm f a).trans ((congrArg (A.total f) same).trans (k.total_comm f a).symm)
  | quantity q t ih =>
    let a : Assignment (Word σ G) (σ.quantityArity q).inputs := ⟨t⟩
    have same : a.map h.onSort = a.map k.onSort := Assignment.ext (fun i => ih i)
    exact (h.quantity_comm q a).trans
      ((congrArg (A.quantity q) same).trans (k.quantity_comm q a).symm)

end SHIGURE.Transport.Equational
