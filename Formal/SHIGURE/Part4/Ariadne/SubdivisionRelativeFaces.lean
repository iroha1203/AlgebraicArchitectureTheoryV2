import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeRestrict
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameCoordinates
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeLayout
import Formal.SHIGURE.Part4.Ariadne.ScopeComplex

/-! # Relative face and three-cell coordinates in Theorem 11.12

## Implementation notes

In degrees two and three, (11.4) only requires vanishing on the fixed
part. Restricting the ambient equivalences keeps their original values
and lets the last square descend without choosing extensions.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K)

/-- The fixed faces are precisely the images of the original fixed
faces, so `faceEquiv` detects vanishing on the fixed part. -/
theorem fixed_faces (c : R.C2 K) :
    c ∈ L.C2 R ↔ F.faceEquiv K c ∈ (layout e L).C2 F.selection := by
  constructor
  · intro hc
    funext b
    rcases b with ⟨_, f, hf, rfl⟩
    exact congrFun (show L.P.cut2 R c = 0 from hc) ⟨f, hf⟩
  · intro hc
    funext b
    exact congrFun (show (layout e L).P.cut2 F.selection (F.faceEquiv K c) = 0 from hc)
      ⟨.inl b.val, b.val, b.property, rfl⟩

/-- The fixed three-cell names and target kernels are unchanged by
`tripleEquiv`, including on cells with substituted words. -/
theorem fixed_triples (c : R.C3 K) :
    c ∈ L.C3 R ↔ F.tripleEquiv K c ∈ (layout e L).C3 F.selection := Iff.rfl

/-- Degree two of the relative comparison in Theorem 11.12, common
to all choices of permitted candidates. -/
def faceScope : L.C2 R ≃+ (layout e L).C2 F.selection :=
  restrictGroup (F.faceEquiv K) _ _ (F.fixed_faces L)

/-- Degree three of the same comparison retains every three-cell value. -/
def tripleScope : L.C3 R ≃+ (layout e L).C3 F.selection :=
  restrictGroup (F.tripleEquiv K) _ _ (F.fixed_triples L)

/-- Theorem 11.12. The ambient comparison of pasted weights induces
the last commuting square of the relative complex for every scope. -/
theorem relative_d2 (c : L.C2 R) :
    (layout e L).d2 F.selection (F.faceScope L c) = F.tripleScope L (L.d2 R c) :=
  Subtype.ext (F.face_square c.val)

end Factor

end SHIGURE.Ariadne.Subdivision
