import Formal.SHIGURE.Part5.Numbering.NumberTuple
import Formal.SHIGURE.Part5.Numbering.NumberDetect

/-!
# 命題D.9・定理16.32　番号付けの有限 étale 全射

## Implementation notes

番号の総数は一つの幾何基点で測る。その上で番号付けと全単射の対応を構成すれば、
開閉な像と基底の連結性から被覆性が従う。各幾何点のファイバーの濃度一定性は仮定しない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q)

/-- 命題D.9 の有限な幾何ファイバーに番号を振る一つの選択。 -/
def enumerate [IsAlgClosed Ω] : Fin (Nat.card (Fiber x q)) ≃ Fiber x q :=
  letI := finite_fiber x q
  (Finite.equivFin _).symm

include e in
/-- 命題D.9 で番号数と根の数が等しければ相異なる根は全ての根を尽くす。 -/
theorem entries_bijective (w : Fiber x (forget q n)) :
    Function.Bijective (entries q n x w) :=
  ⟨entries_injective q n x w, (Finite.injective_iff_surjective_of_equiv e).mp
    (entries_injective q n x w)⟩

/-- 命題D.9 の番号付け被覆の幾何ファイバーは根の全単射の集合。 -/
def orders : Fiber x (forget q n) ≃ (Fin n ≃ Fiber x q) where
  toFun w := Equiv.ofBijective _ (entries_bijective q n x e w)
  invFun v := tuple q n x v.injective
  left_inv w := entries_ext q n x (fun i => entries_tuple q n x (entries_bijective q n x e w).1 i)
  right_inv v := Equiv.ext fun i => entries_tuple q n x v.injective i

/-- 命題D.9 の番号付けに対応する全単射は各座標の値を返す。 -/
theorem orders_apply (w : Fiber x (forget q n)) (i : Fin n) :
    orders q n x e w i = entries q n x w i := rfl

include e in
/-- 命題D.9 の基底の連結性の下で、番号付けの有限 étale 射は全射。
空の根集合には一つの空の番号付けがある。 -/
theorem surjective_forget [ConnectedSpace U] : Surjective (forget q n) := by
  let w := (orders q n x e).symm e
  have hu := image_nonempty_clopen (forget q n) isClopen_univ
    ⟨w.val (IsLocalRing.closedPoint Ω), trivial⟩
  exact ⟨Set.range_eq_univ.mp (by rwa [Set.image_univ] at hu)⟩

end SHIGURE.Diagnostic.Numbering
