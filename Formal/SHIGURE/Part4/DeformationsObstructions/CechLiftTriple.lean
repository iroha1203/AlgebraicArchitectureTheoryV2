import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftDifference

/-! # The triple cocycle of Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

/-- Restricting a difference to a triple subtracts the endpoint restrictions. -/
theorem on_triple (p : L.Choices) (s : Simplex I 2) (i : Fin 3) :
    letI := L.torsor
    component M s i (L.difference p) =
      L.restrict (face_le U s i) (L.endValue p (face s i) 0) -ᵥ
        L.restrict (face_le U s i) (L.endValue p (face s i) 1) :=
  L.restrict_sub _ _ _

/-- The two shorter differences add to the longer one. -/
theorem triangle (p : L.Choices) (s : Simplex I 2) :
    component M s 0 (L.difference p) + component M s 2 (L.difference p) =
      component M s 1 (L.difference p) := by
  letI := L.torsor
  let r (i : Fin 3) (j : Fin 2) := L.restrict (face_le U s i) (L.endValue p (face s i) j)
  have a : r 1 0 = r 0 0 := L.endpoint p s 0 0
  have b : r 2 0 = r 0 1 := L.endpoint p s 0 1
  have c : r 2 1 = r 1 1 := L.endpoint p s 1 1
  rw [on_triple,on_triple,on_triple]
  change (r 0 0 -ᵥ r 0 1) + (r 2 0 -ᵥ r 2 1) = (r 1 0 -ᵥ r 1 1)
  rw [a,b,c,vsub_add_vsub_cancel]

/-- Closedness follows with the signs of the ordered Čech differential. -/
theorem cocycle (p : L.Choices) : delta M 1 (L.difference p) = 0 := by
  funext s
  rw [delta_one,← L.triangle p s,sub_add_eq_sub_sub,sub_self,zero_sub,neg_add_cancel]
  rfl

end Lifts

end SHIGURE.Cech
