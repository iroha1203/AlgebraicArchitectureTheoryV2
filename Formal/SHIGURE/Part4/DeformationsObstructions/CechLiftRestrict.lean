import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftData

/-! # Restriction of differences in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

omit [LinearOrder I] in
/-- The empty region has exactly one lift by triviality and local transitivity. -/
def emptyLift (A : Region U) (h : A.val = ∅) : Unique (L.fiber A) := by
  letI := L.torsor
  letI := L.empty A h
  let p := Classical.choice (L.torsor A).nonempty
  exact ⟨⟨p⟩,fun x => eq_of_vsub_eq_zero (Subsingleton.elim _ _)⟩

omit [LinearOrder I] in
/-- Restriction commutes with composition. -/
theorem restrict_restrict {A B C : Region U} (a : A ≤ B) (b : B ≤ C) (x : L.fiber C) :
    L.restrict a (L.restrict b x) = L.restrict (a.trans b) x := by
  unfold restrict
  rw [show (homOfLE (a.trans b)).op = (homOfLE b).op ≫ (homOfLE a).op from
    Subsingleton.elim _ _, L.P.map_comp]
  rfl

omit [LinearOrder I] in
/-- Taking the unique difference of two lifts commutes with restriction. -/
theorem restrict_sub {A B : Region U} (h : A ≤ B) (x y : L.fiber B) :
    letI := L.torsor
    res M h (x -ᵥ y) = L.restrict h x -ᵥ L.restrict h y := by
  letI := L.torsor
  symm
  apply (eq_vadd_iff_vsub_eq _ _ _).mp
  exact (congrArg (L.restrict h) (vsub_vadd x y).symm).trans (L.compatible h _ _)

/-- Local choices exist even when global lifts do not. -/
def choose : L.Choices := fun s => Classical.choice (L.torsor (overlap U s)).nonempty

end Lifts

end SHIGURE.Cech
