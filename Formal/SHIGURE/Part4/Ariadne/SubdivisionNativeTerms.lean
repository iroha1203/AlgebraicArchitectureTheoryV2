import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeLift
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDisk
import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeVertex
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeDifferential
import Formal.SHIGURE.Part4.Ariadne.ScopeNative

/-! # The direct sum coordinates of Theorem 11.12 on native complexes -/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Each native term of the new complex splits using the old
relative cochains and the middle group only in degrees zero and one. -/
def readTerm : ∀ i, ((layout e L).scopedComplex (F.frame H) (scope e L h S)).X i ≃+
    (L.scopedComplex H S).X i × (Split.disk (ULift.{max u v s r t} F.Mid)).X i
  | 0 => Split.liftPair.{max u v s r t} (F.vertexScope L h S)
  | 1 => Split.liftPair.{max u v s r t} (F.edgeScope L h S)
  | 2 => Split.liftSingle.{max u v s r t} (F.faceScope L).symm
  | 3 => Split.liftSingle.{max u v s r t} (F.tripleScope L).symm
  | _ + 4 => (AddEquiv.prodUnique.symm :
    PUnit.{max u v s r t + 1} ≃+ PUnit × PUnit)

end Factor

end SHIGURE.Ariadne.Subdivision
