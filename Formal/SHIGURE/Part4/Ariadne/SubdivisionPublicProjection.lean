import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicLine

/-! # Commuting public projections in Theorem 11.12 -/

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
open Partition
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)

/-- Project any correction before or after folding it. -/
theorem public_fold (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) :
    F.publicLine k L h O U out
      (split k (layout e L) (project e ⁻¹' O) (part e U) F.selection a).2 =
      (split k L O U R (F.foldLocal L h U a)).2 := by
  apply public_old_ext k L h O U out
  intro b hb hp
  refine (F.readOld_keep k L h O U _ b hb hp).trans ?_
  refine (mask_mem k (layout e L) (part e U) F.selection
    (publicEdges (layout e L) (project e ⁻¹' O)) a ⟨keep e b, hb⟩ hp).trans ?_
  exact (F.fold_keep L h U a b hb).symm.trans
    (mask_mem k L U R _ (F.foldLocal L h U a) ⟨b.val, hb⟩ hp).symm

/-- Projecting a full solution to the public support commutes with
folding. In particular no dependence on the first parameter remains. -/
theorem public_projection (H : Frame K R)
    (a : LocalSolution (F.frame H) (layout e L).P (part e U)) :
    F.publicLine k L h O U out
      (split k (layout e L) (project e ⁻¹' O) (part e U) F.selection a.h).2 =
      (split k L O U R (F.localSolutions L h U H a).1.h).2 :=
  F.public_fold k L h O U out a.h

/-- Any admissible private parameter realizes the same public value.
This includes a region not using the subdivided edge. -/
theorem public_restore (H : Frame K R) (a : LocalSolution H L.P U) (b : F.parameter U) :
    F.publicLine k L h O U out
      (split k (layout e L) (project e ⁻¹' O) (part e U) F.selection
        ((F.localSolutions L h U H).symm (a,b)).h).2 =
      (split k L O U R a.h).2 := by
  rw [F.public_projection, Equiv.apply_symm_apply]

end Factor

end SHIGURE.Ariadne.Subdivision
