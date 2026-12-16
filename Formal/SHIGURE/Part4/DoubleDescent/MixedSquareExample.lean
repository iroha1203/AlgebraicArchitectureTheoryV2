import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareCore
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRead

/-! # The two-point constant sheaf on a nonempty overlap in Example 10.5 -/

noncomputable section
namespace SHIGURE.MixedSquare.Example
open AlgebraicGeometry CategoryTheory Copying ConstSplit


variable (S : Scheme.{0})

/-- The two-point carrier on any member of the cover or any overlap. -/
abbrev two := constantCarrier S Bool

/-- The exchange of the two labels, acting pointwise on all sections. -/
def swap : two S ≅ two S where
  hom := constantCarrierMap S (! ·)
  inv := constantCarrierMap S (! ·)
  hom_inv_id := by
    ext T f
    apply LocallyConstant.ext
    intro p
    exact Bool.not_not ((show LocallyConstant T.unop.left Bool from f) p)
  inv_hom_id := by
    ext T f
    apply LocallyConstant.ext
    intro p
    exact Bool.not_not ((show LocallyConstant T.unop.left Bool from f) p)

/-- Reading one section at a single point separates swap and identity. -/
theorem swap_ne (x : S) : (swap S).hom ≠ 𝟙 (two S) := by
  intro h
  exact (by decide : true ≠ false) (congrArg (fun f : constantCarrier S Bool ⟶ constantCarrier S Bool =>
    read f x false) h)

/-- The coefficient identifications and first declaration identification
are identities. Only the second declaration identification varies. -/
def edges (e : two S ≅ two S) : Edges (two S) (two S) (two S) (two S) :=
  ⟨Iso.refl _, Iso.refl _, e, Iso.refl _⟩

/-- Formula (10.1) demands precisely that the second identification be identity. -/
theorem mixed_iff (e : two S ≅ two S) :
    (edges S e).Mixed ↔ 𝟙 (two S) = e.hom := by
  change CommSq (𝟙 _) e.hom (𝟙 _) (𝟙 _) ↔ _
  exact ⟨fun h => by simpa using h.w, fun h => ⟨by simp [← h]⟩⟩

/-- The identity choice is consistent. Swapping the two labels rules out
every simultaneous realization on a nonempty overlap. -/
theorem contrast (x : S) :
    (edges S (Iso.refl _)).Mixed ∧
      ¬ ∃ X, Nonempty ((edges S (swap S)).Identifications X) := by
  rw [← Edges.mixed_iff, mixed_iff, mixed_iff]
  exact ⟨rfl, (swap_ne S x).symm⟩

end SHIGURE.MixedSquare.Example
