import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftMatching

/-! # The specified obstruction and actual global lifts in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)
universe z
variable {G : Type z} (r : ∀ A : Region U, G → L.fiber A)
  (nat : ∀ {A B : Region U} (h : A ≤ B) (x : G), L.restrict h (r B x) = r A x)

include nat in
/-- A global lift restricts to a strictly matching family. -/
theorem restrict_matches (x : G) :
    L.Matches (fun s => r (overlap U s) x) :=
  fun s => (nat (face_le U s 0) x).trans (nat (face_le U s 1) x).symm

/-- The canonical matching map for the given global restriction data. -/
def matching : G → {p : L.Choices // L.Matches p} :=
  fun x => ⟨_, L.restrict_matches r nat x⟩

/-- Theorem 12.5. The obstruction vanishes exactly when a global lift
exists. The reverse implication uses only functoriality of restriction. -/
theorem specified_zero (strict : Function.Bijective (L.matching r nat)) :
    L.specified = 0 ↔ Nonempty G := by
  rw [matching_iff]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,_⟩ := strict.2 ⟨p,h⟩
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨_, L.restrict_matches r nat x⟩

/-- Every matching correction has a unique global realization under
the full matching hypothesis of Theorem 12.5. -/
theorem unique_global (strict : Function.Bijective (L.matching r nat))
    (p : L.Choices) (h : L.Matches p) :
    ∃! x : G, ∀ s : Simplex I 0, r (overlap U s) x = p s := by
  obtain ⟨x,hx⟩ := strict.2 ⟨p,h⟩
  have e : (fun s : Simplex I 0 => r (overlap U s) x) = p := congrArg Subtype.val hx
  refine ⟨x,fun s => congrFun e s,fun y hy => strict.1 ?_⟩
  exact Subtype.ext ((funext hy).trans e.symm)

end Lifts

end SHIGURE.Cech
