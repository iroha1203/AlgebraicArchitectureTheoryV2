import Formal.SHIGURE.Part4.Ariadne.FreezeSupportKernel
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnData
import Formal.SHIGURE.Part4.Ariadne.FreezeCharData
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData

/-! # Reading both annihilators on the frozen edges -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

/-- In the finite coefficient case the annihilator consists of
characters determined by the frozen coordinates alone. -/
theorem character_support (m : ℕ) (χ : Characters m (L.C1 R T)) :
    χ.toIntLinearMap ∈ annihilator (fractions m) (AddSubgroup.toIntSubmodule (allowed L R i)) ↔
      ∀ x, χ x = χ (retain L R T (frozen L S T) x) := by
  rw [mem_ann, ← reads_frozen L R i]
  exact ⟨fun h x hx => h hx, fun h _ hx => h _ hx⟩

variable (k : Type*) [Field k] [∀ x, Module k (R.A x)]

/-- In the vector space case the same test applies to linear functionals. -/
theorem linear_support (χ : edges L (R := R) k T →ₗ[k] k) :
    χ ∈ annihilator k (includeEdges L (R := R) i k).range ↔
      ∀ x, χ x = χ (retain L R T (frozen L S T) x) := by
  rw [mem_ann]
  exact (show (includeEdges L (R := R) i k).range ≤ χ.ker ↔
    ∀ x ∈ allowed L R i, χ.toAddMonoidHom x = 0 from
    ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩).trans (reads_frozen L R i χ.toAddMonoidHom)

end SHIGURE.Ariadne.Freeze
