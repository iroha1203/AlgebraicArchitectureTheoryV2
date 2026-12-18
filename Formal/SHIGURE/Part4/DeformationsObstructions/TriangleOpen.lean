import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleWhole
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCompatible

/-! # The open cover and its ordered products (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace

/-- The site used for both choices of law. -/
abbrev J := Opens.grothendieckTopology Point

/-- The full space as an object of the site. -/
abbrev W : Opens Point := ⊤

/-- The three inclusions into the full space. -/
def U (i : Fin 3) : Over W := Over.mk (homOfLE (show patch i ≤ W from le_top))

/-- The actual generated sieve is covering. -/
theorem covers : Sieve.ofArrows (fun i => (U i).left) (SiteCech.arrows U) ∈ J W := by
  intro x _
  obtain ⟨i,h⟩ := covered x
  exact ⟨patch i,(U i).hom,Sieve.ofArrows_mk _ (SiteCech.arrows U) i,h⟩

/-- Intersection over all positions. -/
def region {n : ℕ} (s : Fin (n + 1) → Fin 3) : Opens Point :=
  ⟨⋂ i, (patch (s i) : Set Point), isOpen_iInter_of_finite fun i => (patch (s i)).isOpen⟩

/-- Membership is tested at each occurrence. -/
theorem mem_region {n : ℕ} (s : Fin (n + 1) → Fin 3) (x : Point) :
    x ∈ region s ↔ ∀ i, x ∈ patch (s i) := by
  exact Set.mem_iInter

end SHIGURE.Triangle
