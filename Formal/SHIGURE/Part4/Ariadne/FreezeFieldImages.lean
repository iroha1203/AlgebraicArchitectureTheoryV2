import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnField

/-! # Linear scope inclusions and dual differentials in Theorem 11.23

The scalar law for kernel transport gives the vector spaces in (11.4).
The frame supplies the complex identity. The two annihilator formulas
use extension of linear functionals and hold in arbitrary dimension.
-/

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

/-- The degree-zero inclusion of (11.4) keeps every vertex coordinate. -/
def includeVertices : vertices L k lin S →ₗ[k] vertices L k lin T :=
  { L.inc0 R i with map_smul' := fun _ _ => rfl }

/-- Enlarging permissions preserves the linear change made by a vertex label. -/
theorem vertexD_comp_includeVertices :
    (vertexD L k lin T).comp (includeVertices L i k lin) =
      (includeEdges L (R := R) i k).comp (vertexD L k lin S) :=
  LinearMap.ext fun b => L.d0_inc0 R i b

/-- The face group in (11.4) is common to both scopes. -/
theorem edgeD_comp_includeEdges :
    (edgeD L k lin T).comp (includeEdges L (R := R) i k) = edgeD L k lin S :=
  LinearMap.ext fun h => L.d1_inc1 R i h

include H in
/-- The frame identity places every permitted linear change in the cycle space. -/
theorem edgeD_comp_vertexD (T : Set L.Candidate) :
    (edgeD L k lin T).comp (vertexD L k lin T) = 0 :=
  LinearMap.ext fun b => L.d1_d0 T H b

/-- Theorem 11.23 identifies the annihilators of changes and cycles
with the kernel and image of the respective dual differentials. -/
theorem field_images (T : Set L.Candidate) :
    annihilator k (vertexD L k lin T).range = (pull k (vertexD L k lin T)).ker ∧
    annihilator k (edgeD L k lin T).ker = (pull k (edgeD L k lin T)).range :=
  ⟨(linear_images (vertexD L k lin T)).1, (linear_images (edgeD L k lin T)).2⟩

end SHIGURE.Ariadne.Freeze
