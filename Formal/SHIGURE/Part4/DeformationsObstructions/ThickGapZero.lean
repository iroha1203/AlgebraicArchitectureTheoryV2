import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGap

/-! # Isomorphic actual lifts are exactly those with zero difference class (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

open CategoryTheory
namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)
variable [∀ x, Module.Free k (P.A x)]
variable (e : (P.extend B).Aligned K) (g h l : S.Actual L E)

/-- All comparisons, including nontrivial ones on the free vertices,
are detected by the relative coboundary criterion. -/
theorem gap_zero :
    S.gap L E e g h = 0 ↔ Nonempty (h ⟶ g) := by
  rw [gap,Cohomology.zero_iff]
  change (∃ b, (P.tensor (Kernel π)).r0 K L E b = S.coord L E g - S.coord L E h) ↔
    Nonempty (S.Arrow L E h g)
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨⟨(P.gauges π).symm b.val,fun i hi => (P.stationary π _ i).mpr ?_,
      (S.translate_iff L E h g _).mpr ?_⟩⟩
    · rw [Equiv.apply_symm_apply]
      exact b.property.1 i hi
    · rw [Equiv.apply_symm_apply]
      have p := congrArg Subtype.val hb
      rw [r0_val] at p
      rw [p]
      exact congrArg Subtype.val (add_sub_cancel (S.coord L E h) (S.coord L E g)).symm
  · rintro ⟨b⟩
    have t := (S.translate_iff L E h g b.val).mp b.property.2
    have d : (P.tensor (Kernel π)).d0 (P.gauges π b.val) =
        (S.coord L E g).val - (S.coord L E h).val := by
      rw [t,add_sub_cancel_left]
    have v : P.gauges π b.val ∈ (P.tensor (Kernel π)).vertices K L E := by
      rw [vertex_iff,d]
      exact ⟨fun i hi => (P.stationary π _ i).mp (b.property.1 i hi),
        Submodule.sub_mem _ (S.coord L E g).property (S.coord L E h).property⟩
    exact ⟨⟨_,v⟩,Subtype.ext d⟩

end Source
end Core

end SHIGURE.AffineReduction
