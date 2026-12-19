import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# 定理15.8　適合する持ち上げと制限の核

## Implementation notes

適合条件を満たす元を Γ の元として扱う。値域を Δ に制限した準同型は後の群切断に使う。個々のファイバーは Q の任意の元で定義できる。
-/

namespace SHIGURE.Transport.Lifting

variable {G Q : Type*} [Group G] [Group Q] (r : G →* Q)
  (Γ : Subgroup G) (Δ : Subgroup Q)

/-- 定理15.8 の適合持ち上げ。元の群の部分群 Γ に属し、像が指定した δ と一致する。 -/
abbrev Fiber (δ : Q) := {g : Γ // r g = δ}

/-- 定理15.8 の L。Γ 上で r の値が単位元になる部分群。 -/
def kernel := (r.comp Γ.subtype).ker

/-- 定理15.8 の L の所属条件を元の準同型で読む。 -/
theorem mem_kernel (g : Γ) : g ∈ kernel r Γ ↔ r g = 1 := Iff.rfl

/-- 定理15.8 の保存条件を用いた §15.5 の制限準同型。 -/
def restricted (h : Γ.map r ≤ Δ) : Γ →* Δ :=
  (r.comp Γ.subtype).codRestrict Δ fun g => h ⟨g, g.property, rfl⟩

/-- §15.5 の制限準同型の値。 -/
theorem restricted_apply (h : Γ.map r ≤ Δ) (g : Γ) :
    (restricted r Γ Δ h g : Q) = r g := rfl

/-- 定理15.8 の核は §15.5 の制限準同型の核と一致する。 -/
theorem restricted_ker (h : Γ.map r ≤ Δ) :
    (restricted r Γ Δ h).ker = kernel r Γ := by
  ext g
  rw [MonoidHom.mem_ker, mem_kernel]
  exact Subtype.ext_iff

end SHIGURE.Transport.Lifting
