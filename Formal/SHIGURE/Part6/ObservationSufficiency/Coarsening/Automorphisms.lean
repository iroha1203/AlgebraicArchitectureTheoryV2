import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Naturality
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Data.Fintype.Perm

/-!
# 構成20.8　自己同型群の有限列挙

## Implementation notes

三つの全単射の直積を有限列挙し、原始表に関する等式だけを検査する。
この方法は安全性や極大性の判定を自己同型の生成に使わない。
mathlib の `Aut` は逆射も含むので、原始条件から逆が定まることを利用して
一つの向きの三つの写像を列挙する。
-/

namespace SHIGURE.Coarsening.Table

open CategoryTheory
universe u
variable (M N : Table.{u})

/-- 構成20.8 の同型の全列挙。三つの有限な全単射表を比較して絞り込む。 -/
instance : Fintype (M.Iso N) :=
  Fintype.ofEquiv
    {p : (M.S ≃ N.S) × (M.T ≃ N.T) × (M.V ≃ N.V) //
      (∀ x, p.2.1 (M.read x) = N.read (p.1 x)) ∧
      (∀ x y, M.edge x y ↔ N.edge (p.2.2 x) (p.2.2 y)) ∧
      (∀ x y, M.support x y ↔ N.support (p.2.2 x) (p.2.1 y))}
    { toFun := fun p => ⟨p.val.1, p.val.2.1, p.val.2.2, p.property.1,
        p.property.2.1, p.property.2.2⟩
      invFun := fun a => ⟨(a.s, a.t, a.v), a.read, a.edge, a.support⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- 同型の等号は三つの有限表で検査できる。 -/
instance : DecidableEq (M.Iso N) :=
  fun a b => decidable_of_iff (a.s = b.s ∧ a.t = b.t ∧ a.v = b.v)
    ⟨fun h => Table.Iso.ext h.1 h.2.1 h.2.2, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- 定理20.9 の `Aut(M)` と原始条件を満たす三つの置換の対応。 -/
def automorphismEquiv : Aut M ≃ M.Iso M := Groupoid.isoEquivHom M M

/-- 構成20.8 の自己同型群そのものを有限列挙する。 -/
def automorphisms : Finset (Aut M) :=
  Finset.univ.map M.automorphismEquiv.symm.toEmbedding

/-- `automorphisms` はすべての自己同型を含む。 -/
theorem mem_automorphisms (a : Aut M) : a ∈ M.automorphisms :=
  Finset.mem_map.mpr ⟨M.automorphismEquiv a, Finset.mem_univ _,
    M.automorphismEquiv.symm_apply_apply a⟩

/-- 定理20.9 の固定条件は有限列挙した自己同型を検査すれば判定できる。 -/
instance (R : M.Candidate) : Decidable (M.Fixed R) :=
  inferInstanceAs (Decidable (∀ a : M.Iso M, a.transport R = R))

/-- 定理20.9 の固定条件を mathlib の自己同型群で読む。 -/
theorem fixed_iff_automorphisms (R : M.Candidate) :
    M.Fixed R ↔ ∀ a ∈ M.automorphisms, (M.automorphismEquiv a).transport R = R := by
  constructor
  · exact fun h _ _ => h _
  · intro h a
    obtain ⟨b, rfl⟩ := M.automorphismEquiv.surjective a
    exact h b (M.mem_automorphisms b)

/-- 定理20.9 の否定時に使う、一つの候補を動かす全自己同型の計算。 -/
def movers (R : M.Candidate) : Finset (M.Iso M) :=
  Finset.univ.filter fun a => a.transport R ≠ R

/-- `movers` に含まれることが固定条件への反証になる。 -/
theorem mem_movers (R : M.Candidate) (a : M.Iso M) :
    a ∈ M.movers R ↔ a.transport R ≠ R :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- 自己同型の有限検査が失敗すれば、動かす自己同型の表は非空。 -/
theorem movers_nonempty (R : M.Candidate) : (M.movers R).Nonempty ↔ ¬ M.Fixed R := by
  constructor
  · exact fun ⟨a, ha⟩ h => (M.mem_movers R a).mp ha (h a)
  · intro h
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact ⟨a, (M.mem_movers R a).mpr ha⟩

end SHIGURE.Coarsening.Table
