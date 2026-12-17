import Formal.SHIGURE.Part4.DeformationsObstructions.SiteNerve

/-! # Projection to a subtuple of an ordered fiber product -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
namespace Nerve
variable {U} (N : Nerve U)

/-- For the products of Section 12.7, reindexing is contravariant by universality. -/
def reindex (s : Fin (n+1) → I) (a : Fin (m+1) → Fin (n+1)) :
    N.obj s ⟶ N.obj (s ∘ a) :=
  Fan.IsLimit.lift (N.limit (s ∘ a)) (fun i => N.proj s (a i))

/-- Projection selects the actual position in the original tuple. -/
theorem reindex_proj (s : Fin (n+1) → I) (a : Fin (m+1) → Fin (n+1)) (i : Fin (m+1)) :
    N.reindex s a ≫ N.proj (s ∘ a) i = N.proj s (a i) :=
  Fan.IsLimit.fac (N.limit (s ∘ a)) (fun j => N.proj s (a j)) i

/-- Keeping all positions fixes the product. -/
theorem reindex_id (s : Fin (n+1) → I) : N.reindex s id = 𝟙 (N.obj s) := by
  refine Fan.IsLimit.hom_ext (N.limit s) _ _ (fun i => ?_)
  rw [Category.id_comp]
  exact N.reindex_proj s id i

/-- Composition of tuple maps is computed by composition on indices. -/
theorem reindex_comp (s : Fin (n+1) → I) (a : Fin (m+1) → Fin (n+1))
    (b : Fin (l+1) → Fin (m+1)) :
    N.reindex s a ≫ N.reindex (s ∘ a) b = N.reindex s (a ∘ b) := by
  refine Fan.IsLimit.hom_ext (N.limit (s ∘ a ∘ b)) _ _ (fun i => ?_)
  rw [Category.assoc]
  change N.reindex s a ≫ N.reindex (s ∘ a) b ≫ N.proj ((s ∘ a) ∘ b) i = N.reindex s (a ∘ b) ≫ N.proj (s ∘ a ∘ b) i
  rw [N.reindex_proj,N.reindex_proj,N.reindex_proj]
  rfl

end Nerve

end SHIGURE.SiteCech
