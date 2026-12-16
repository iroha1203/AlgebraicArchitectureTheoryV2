import Formal.SHIGURE.Part4.Ariadne.OmegaData

/-! # The image of the connecting map in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Omega
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect HomologicalComplex
universe o u v w t i j m n s r

/-- A class vanishes under the map to the biproduct precisely when its two
components vanish. The reverse direction expands the lift along the inclusions. -/
theorem homology_lift_zero_iff {A B C : CochainComplex Ab.{o} ℕ}
    (f : A ⟶ B) (g : A ⟶ C) (k : ℕ) (x : A.homology k) :
    (homologyMap (biprod.lift f g) k).hom x = 0 ↔
      ((homologyMap f k).hom.prod (homologyMap g k).hom) x = 0 := by
  constructor
  · intro h
    change ((homologyMap f k).hom x, (homologyMap g k).hom x) =
      ((0 : B.homology k), (0 : C.homology k))
    refine congrArg₂ Prod.mk ?_ ?_
    · rw [← biprod.lift_fst f g, homologyMap_comp, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply, h, map_zero]
    · rw [← biprod.lift_snd f g, homologyMap_comp, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply, h, map_zero]
  · intro h
    have hf : (homologyMap f k).hom x = 0 := congrArg Prod.fst h
    have hg : (homologyMap g k).hom x = 0 := congrArg Prod.snd h
    rw [biprod.lift_eq, homologyMap_add, homologyMap_comp, homologyMap_comp]
    change (homologyMap (biprod.inl : B ⟶ B ⊞ C) k).hom ((homologyMap f k).hom x) +
      (homologyMap (biprod.inr : C ⟶ B ⊞ C) k).hom ((homologyMap g k).hom x) = 0
    rw [hf, hg, map_zero, map_zero, add_zero]

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (P U W : Closed K) (H : Frame K R)

/-- Exactness at global degree two in (11.6) identifies the image of the
connecting map with the kernel of restriction to both pieces. -/
theorem range_eq (c : Closed.Covers (pieces U W)) :
    (connecting P U W H c).hom.range = (restrictions P U W H).ker := by
  have hex := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((short_exact P U W H c).homology_exact₁ 1 2 rfl)
  apply AddSubgroup.ext
  intro x
  refine (hex x).symm.trans ?_
  exact homology_lift_zero_iff (toPiece P U H) (toPiece P W H) 2 x

end SHIGURE.Ariadne.Omega
