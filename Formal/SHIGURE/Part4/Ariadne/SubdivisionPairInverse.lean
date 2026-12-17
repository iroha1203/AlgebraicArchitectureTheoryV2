import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairForward
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairBackward

/-! # Strict recovery in both directions of Theorem 11.12 -/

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

/-- The first component of equality transport carries no
reidentification, even for a dependent change of endpoints. -/
private theorem transport_app {M : Type t}
    {U W : Repair H L S × Codiscrete M} (g : U = W) (x : V) :
    (eqToHom g).1.app x = 1 := by
  cases g
  rfl

/-- The contraction followed by expansion recovers every actual
lift and every reidentification, including the inserted component. -/
theorem forward_backward :
    F.pairForward L h S H ⋙ F.pairBackward L h S H = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A =>
    (F.repairPair L h S H).symm_apply_apply A) ?_
  intro A B f
  apply Reident.ext
  intro x
  rw [Reident.comp_app, Reident.comp_app, Reident.eqToHom_app, Reident.eqToHom_app,
    one_mul, mul_one]
  cases x with
  | old => rfl
  | mid =>
    exact congrArg (F.selection.vertical (x := Node.mid)) (F.middle_label L h S H f).symm

/-- Expanding and contracting recovers the chosen parameter and
the entire old reidentification. The second arrow is unique. -/
theorem backward_forward :
    F.pairBackward L h S H ⋙ F.pairForward L h S H = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A =>
    (F.repairPair L h S H).apply_symm_apply A) ?_
  intro A B f
  apply CategoryTheory.Prod.hom_ext
  · apply Reident.ext
    intro x
    let P := F.repairPair L h S H
    change _ = Reident.app ((eqToHom (P.apply_symm_apply A)).1 ≫ f.1 ≫
      (eqToHom (P.apply_symm_apply B).symm).1) x
    rw [Reident.comp_app, Reident.comp_app, transport_app, transport_app, one_mul, mul_one]
    rfl
  · exact @Subsingleton.elim Unit _ _ _

/-- The pair construction of Theorem 11.12, with both inverse laws
strict as shown by the two functor equalities. -/
def pairEquivalence :
    Repair (F.frame H) (layout e L) (scope e L h S) ≌
      Repair H L S × Codiscrete F.Mid :=
  CategoryTheory.Equivalence.mk (F.pairForward L h S H) (F.pairBackward L h S H)
    (eqToIso (F.forward_backward L h S H).symm) (eqToIso (F.backward_forward L h S H))

end Factor

end SHIGURE.Ariadne.Subdivision
