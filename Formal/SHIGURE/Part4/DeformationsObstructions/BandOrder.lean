import Formal.SHIGURE.Part4.DeformationsObstructions.BandCoherent
import Formal.SHIGURE.Part4.DeformationsObstructions.BandReverse

/-! # Restricting ordered triple compatibility in Proposition 12.7 -/

noncomputable section
namespace SHIGURE.Banded.Transitions
open Cech CategoryTheory
universe u v t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {g : Transitions D} {A : Region U} {i j k : I}

/-- The ordered two-simplex supplies the transition equation on every smaller
region by functoriality of restriction, even for an empty intersection. -/
theorem Coherent.link_comp (hg : g.Coherent)
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (e : i < j) (d : j < k) :
    g.link hj hk d ≫ g.link hi hj e = g.link hi hk (e.trans d) := by
  let s : Simplex I 2 := OrderEmbedding.ofStrictMono
    (fun n : Fin 3 => if n = 0 then i else if n = 1 then j else k) (by
      intro x y h
      rcases (show ∀ a b : Fin 3, a < b →
          (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by decide) x y h with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact e
      · exact e.trans d
      · exact d)
  have h : A ≤ overlap U s := by
    intro x hx n
    rcases (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) n with rfl | rfl | rfl
    · exact hi hx
    · exact hj hx
    · exact hk hx
  have hc := congrArg (D.cut h (i := here (s 2) (overlap_le U s 2))
    (j := here (s 0) (overlap_le U s 0))) (hg s)
  rw [D.cut_comp, g.cut_link, g.cut_link, g.cut_link] at hc
  exact hc

/-- The identity on a repeated index extends the ordered equation to
nondecreasing triples before the orientation of the arrows is changed. -/
theorem Coherent.entry_comp_of_le (hg : g.Coherent)
    (hi : A ≤ piece U i) (hj : A ≤ piece U j) (hk : A ≤ piece U k)
    (e : i ≤ j) (d : j ≤ k) :
    g.entry hj hk ≫ g.entry hi hj = g.entry hi hk := by
  rcases e.eq_or_lt with rfl | e
  · rw [g.entry_self hi, Category.comp_id]
  rcases d.eq_or_lt with rfl | d
  · rw [g.entry_self hj, Category.id_comp]
  rw [g.entry_of_lt hj hk d, g.entry_of_lt hi hj e, g.entry_of_lt hi hk (e.trans d)]
  exact hg.link_comp hi hj hk e d

end SHIGURE.Banded.Transitions
