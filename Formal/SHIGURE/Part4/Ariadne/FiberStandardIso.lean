import Formal.SHIGURE.Part4.Ariadne.FiberStandardDifferential
import Formal.SHIGURE.Part4.Ariadne.FiberStandardCommutes

/-! # Standard mapping cone comparison for Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Cone
open CategoryTheory CochainComplex
universe u

variable {C D : CochainComplex Ab.{u} ℕ}
variable (F : C ⟶ D)

/-- The standard cone of the comparison extended by zero. -/
abbrev standard : CochainComplex Ab.{u} ℤ :=
  mappingCone (HomologicalComplex.extendMap F ComplexShape.embeddingUpNat)

/-- Read an element of the standard cone in the coordinates used for lifts. -/
def readCone (i : ℤ) : (standard F).X i ≃+ term C D i :=
  (coords (HomologicalComplex.extendMap F ComplexShape.embeddingUpNat) i).trans
    (collapse C D i)

/-- The reading preserves every consecutive differential. -/
theorem readCone_d (i : ℤ) (x : (standard F).X i) :
    readCone F (i+1) ((standard F).d i (i+1) x) = diff F i (readCone F i x) := by
  unfold readCone standard
  rw [AddEquiv.trans_apply, coords_d]
  exact collapse_d F i _

/-- The complex used in the fiber classification is isomorphic to the
standard mapping cone of the extended comparison, in all degrees. -/
def standardIso : standard F ≅ complex F :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (readCone F i).toAddCommGrpIso) (by
      intro i j h
      obtain rfl : i + 1 = j := h
      rw [complex_d]
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => (readCone_d F i x).symm))

end SHIGURE.Ariadne.Recovery.Cone
