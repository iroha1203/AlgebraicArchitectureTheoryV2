import Formal.SHIGURE.Part4.Ariadne.FaceQuotientDifferential
import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups

/-! # The original additive cohomology classes of Theorem 11.5 -/

noncomputable section
namespace SHIGURE.Ariadne.FaceQuotient
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable (H : Frame K R)

/-- The same closed face cochain, now in the kernel of the
induced map of Theorem 11.8. -/
def cycleMap : L.Z2 R →+ LinearMap.ker (induced k L R lin H) where
  toFun z := includeCycle k L R lin H z
  map_zero' := map_zero (includeCycle k L R lin H)
  map_add' x y := map_add (includeCycle k L R lin H) x y

/-- A closed cochain maps to zero precisely if its original
full-permission class in (11.5) is zero. -/
theorem cycle_zero (z : L.Z2 R) :
    cycleMap k L R lin H z = 0 ↔ L.class2 Set.univ H z = 0 := by
  rw [L.class2_zero_iff]
  have h : cycleMap k L R lin H z = 0 ↔
      (LinearMap.range (globalD1 k lin L.P)).mkQ z.val = 0 :=
    ⟨fun a => congrArg Subtype.val a, fun a => Subtype.ext a⟩
  rw [h, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun ⟨x, hx⟩ => ⟨⟨x.val, x.property, fun d hd => (hd (Set.mem_univ d)).elim⟩, hx⟩,
    fun ⟨x, hx⟩ => ⟨⟨x.val, x.property.1⟩, hx⟩⟩

end SHIGURE.Ariadne.FaceQuotient
