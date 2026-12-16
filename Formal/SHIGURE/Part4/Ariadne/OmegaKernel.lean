import Formal.SHIGURE.Part4.Ariadne.OmegaData

/-! # The kernel of the connecting map in Theorem 11.6

## Implementation notes

Compute the image of the difference using the biproduct projections
and signed inclusions on complexes. This avoids choosing coordinates
for the cohomology of a biproduct.
-/

noncomputable section
namespace SHIGURE.Ariadne.Omega
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect HomologicalComplex
universe o u v w t i j m n s r

/-- The image calculation for (11.6) in any degree. The negative of the
second inclusion cancels the minus sign of the second restriction. -/
private theorem difference_range {A B C : CochainComplex Ab.{o} ℕ}
    (f : A ⟶ C) (g : B ⟶ C) (k : ℕ) :
    (homologyMap ((biprod.fst : A ⊞ B ⟶ A) ≫ f - (biprod.snd : A ⊞ B ⟶ B) ≫ g) k).hom.range =
      (homologyMap f k).hom.range ⊔ (homologyMap g k).hom.range := by
  apply le_antisymm
  · rw [homologyMap_sub, homologyMap_comp, homologyMap_comp, AddCommGrpCat.hom_sub,
      AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp]
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    refine sub_mem ?_ ?_
    · exact AddSubgroup.mem_sup_left ⟨_, rfl⟩
    · exact AddSubgroup.mem_sup_right ⟨_, rfl⟩
  · let d : A ⊞ B ⟶ C := biprod.fst ≫ f - biprod.snd ≫ g
    have factor {T : CochainComplex Ab.{o} ℕ} (a : T ⟶ A ⊞ B) :
        (homologyMap (a ≫ d) k).hom.range ≤ (homologyMap d k).hom.range := by
      rw [homologyMap_comp, AddCommGrpCat.hom_comp]
      rintro _ ⟨x, rfl⟩
      exact ⟨(homologyMap a k).hom x, rfl⟩
    apply sup_le
    · have hl : biprod.inl ≫ d = f := by
        unfold d
        rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, biprod.inl_fst,
          biprod.inl_snd, Category.id_comp, zero_comp, sub_zero]
      have h := factor (biprod.inl : A ⟶ A ⊞ B)
      rw [hl] at h
      exact h
    · have hr : (-(biprod.inr : B ⟶ A ⊞ B)) ≫ d = g := by
        unfold d
        rw [Preadditive.neg_comp, Preadditive.comp_sub, ← Category.assoc, ← Category.assoc,
          biprod.inr_fst, biprod.inr_snd, zero_comp, Category.id_comp, zero_sub, neg_neg]
      have h := factor (-(biprod.inr : B ⟶ A ⊞ B))
      rw [hr] at h
      exact h

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (P U W : Closed K) (H : Frame K R)

/-- For the closed cover of Theorem 11.6, exactness at the overlap identifies
the kernel of the connecting map with the subgroup in (11.7). -/
theorem kernel_eq (c : Closed.Covers (pieces U W)) :
    (connecting P U W H c).hom.ker = changes P U W H := by
  calc
    _ = (homologyMap (difference P U W H) 1).hom.range := by
      have h := (short_exact P U W H c).homology_exact₃ 1 2 rfl
      rw [ShortComplex.ab_exact_iff_function_exact] at h
      exact SetLike.ext h
    _ = _ := difference_range (Mayer.left P U W H) (Mayer.right P U W H) 1

end SHIGURE.Ariadne.Omega
