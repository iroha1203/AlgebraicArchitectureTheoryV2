import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData
import Formal.SHIGURE.Part4.Ariadne.FreezeInputQuotient
import Formal.SHIGURE.Part4.Ariadne.FreezeQuotData
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The two linear class maps for nested scopes -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- Corestrict the reidentification differential to the kernel of the face equation. -/
def cycleD (T : Set L.Candidate) :
    vertices L k lin T →ₗ[k] (edgeD L k lin T).ker :=
  (vertexD L k lin T).codRestrict _ fun b => L.d1_d0 T H b

/-- The cokernel of a linear map, retaining the indicated scalar ring. -/
abbrev cokernel {F A B : Type*} [Field F] [AddCommGroup A] [AddCommGroup B]
    [Module F A] [Module F B] (f : A →ₗ[F] B) := B ⧸ f.range

/-- Use the same quotient as in (11.5), now with its quotient vector space structure. -/
abbrev classes (T : Set L.Candidate) :=
  cokernel (F := k) (A := ↥(vertices L k lin T)) (B := ↥(edgeD L k lin T).ker) (cycleD L H k lin T)

/-- Read the vector space in the original additive cohomology group. -/
def readClasses (T : Set L.Candidate) : classes L H k lin T ≃+ L.H1 T H :=
  AddEquiv.refl _

/-- Projection from the ambient cycles. -/
def fieldWhole (T : Set L.Candidate) :
    Projection (vertexD L k lin T).range (edgeD L k lin T).ker (classes L H k lin T) where
  le := by
    rintro _ ⟨b,rfl⟩
    exact L.d1_d0 T H b
  q := { L.class1 T H with map_smul' := fun _ _ => rfl }
  onto := Cohomology.onto (L.d0 R T) (L.d1 R T) (L.d1_d0 T H)
  zero z := L.class1_zero_iff T H z

/-- Projection from the intersection with the smaller edge space. -/
def fieldSmaller :
    Projection ((vertexD L k lin T).range ⊓ (includeEdges L (R := R) i k).range)
      ((edgeD L k lin T).ker ⊓ (includeEdges L (R := R) i k).range) (classes L H k lin S) where
  le := inf_le_inf (fieldWhole L H k lin T).le le_rfl
  q := { project L i H with map_smul' := fun _ _ => rfl }
  onto := project_onto L i H
  zero z := by
    change z ∈ (project L i H).ker ↔ _
    rw [kernel L i H]
    rfl

end SHIGURE.Ariadne.Freeze
