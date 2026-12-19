import Formal.SHIGURE.Part5.Transport.SetQuotient

/-!
# 構成14.6b　生成した合同関係による因子化

## Implementation notes

構造射の各成分の核を使うことで、商への降下を生成対の検査に帰着させる。
操作の保存は引数の同時持ち上げで証明する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {σ : Signature.{u}} {A B : Structure σ}

/-- 構造射の各成分の核は演算で閉じている。 -/
theorem kernel (h : A ⟶ B) : Compatible A (fun s => Setoid.ker (h.onSort s)) where
  total f x y e := (h.total_comm f x).trans
    ((congrArg (B.total f) (Assignment.ext e)).trans (h.total_comm f y).symm)
  quantity q x y e := (h.quantity_comm q x).trans
    ((congrArg (B.quantity q) (Assignment.ext e)).trans (h.quantity_comm q y).symm)

variable [IsEmpty σ.Rel] [IsEmpty σ.Partial] {D : Pairs A}
    (h : A ⟶ B) (e : ∀ s x y, D s x y → h.onSort s x = h.onSort s y)

/-- 生成対を同一視する射を各商集合に降ろす。 -/
def descend (s) : (quotient (compatible A D)).carrier s → B.carrier s :=
  Quotient.lift (h.onSort s) (fun _ _ v => least A D (kernel h) e s v)

/-- 商で評価すると元の射と一致する。 -/
theorem descend_apply (s) (x : A.carrier s) :
    descend h e s ((project (compatible A D)).onSort s x) = h.onSort s x := rfl

/-- 生成対を同一視する構造射を商に降ろす。 -/
def factor : quotient (compatible A D) ⟶ B where
  onSort := descend h e
  total_comm f x := by
    obtain ⟨y,rfl⟩ := assignment_surjective (compatible A D) _ x
    rw [← (project (compatible A D)).total_comm]
    exact h.total_comm f y
  quantity_comm q x := by
    obtain ⟨y,rfl⟩ := assignment_surjective (compatible A D) _ x
    rw [← (project (compatible A D)).quantity_comm]
    exact h.quantity_comm q y
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- 商射との合成はもとの射を返す。 -/
theorem project_factor : project (compatible A D) ≫ factor h e = h := by
  apply StructureMap.ext
  intros
  rfl

/-- 商射の全射性から、降下させた射の一意性を得る。 -/
theorem project_ext {J : ∀ s, Setoid (A.carrier s)} (c : Compatible A J)
    {f g : quotient c ⟶ B} (eq : project c ≫ f = project c ≫ g) : f = g := by
  apply StructureMap.ext
  intro s x
  obtain ⟨y,rfl⟩ := project_surjective c s x
  exact congrArg (fun j : A ⟶ B => j.onSort s y) eq

end SHIGURE.Transport.Equational
