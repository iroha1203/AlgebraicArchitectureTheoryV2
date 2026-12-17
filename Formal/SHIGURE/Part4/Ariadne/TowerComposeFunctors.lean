import Formal.SHIGURE.Part4.Ariadne.TowerComposeCells
import Formal.SHIGURE.Part4.Ariadne.TowerComposeIdentity
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead

/-! # Identity and composition on actual repair groupoids in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n' w'' t'' i'' j'' m'' n''
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {E'' : Type w''} [Category.{t''} E''] {B'' : Type i''} [Category.{j''} B'']
  {D'' : Type m''} [Category.{n''} D''] {p'' : E'' ⥤ B''} {q'' : B'' ⥤ D''}
  {Z : V → E''} {R'' : Selection p'' q'' Z} {H'' : Frame K R''}
  {T : Triple p q p' q' X Y} {U : Triple p' q' p'' q'' Y Z}

variable (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (k : Preserves U H' H'')

/-- Composing comparisons on solution coordinates gives the image of each
correction and each reidentification under the composite. -/
theorem Preserves.solutions_comp :
    (h.comp k).solutions L S = h.solutions L S ⋙ k.solutions L S := by
  refine CategoryTheory.Functor.ext (fun a => Solution.ext (Subtype.ext (map1_comp T U R' R'' a.h.val))) ?_
  intro a b g
  apply Translation.ext
  rw [Translation.comp_b, Translation.comp_b, Translation.eqToHom_b, Translation.eqToHom_b,
    zero_add, add_zero]
  exact Subtype.ext (map0_comp T U R' R'' g.b.val)

/-- Comparing with the identity does not change any solution or translation. -/
theorem solutions_id (H : Frame K R) : (preserves_identity H).solutions L S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun a => Solution.ext (Subtype.ext (map1_id a.h.val))) ?_
  intro a b g
  apply Translation.ext
  rw [Translation.comp_b, Translation.comp_b, Translation.eqToHom_b, Translation.eqToHom_b,
    zero_add, add_zero]
  exact Subtype.ext (map0_id g.b.val)

/-- Strict recovery through the middle tower cancels from the composite. -/
theorem Preserves.repairs_comp :
    (h.comp k).repairs L S = h.repairs L S ⋙ k.repairs L S := by
  rw [Preserves.repairs, Preserves.repairs, Preserves.repairs, h.solutions_comp L S k]
  simp only [Functor.assoc]
  rw [← Functor.assoc (realizeFunctor H' L S) (solveFunctor H' L S),
    realize_solve_id, Functor.id_comp]

/-- Identity on actual repairs and on every automorphism. -/
theorem repairs_id (H : Frame K R) : (preserves_identity H).repairs L S = 𝟭 _ := by
  rw [Preserves.repairs, solutions_id, Functor.id_comp, solve_realize_id]

end SHIGURE.Ariadne.TowerMap
